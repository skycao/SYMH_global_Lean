/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerLocalizedRemainderRegularity

import YangMillsGlobal.Heat.OneFormRayTransportComponents
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport

/-! # The cutoff term of the localized time-zero Mehler remainder -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]

private theorem planePartialV_congr_nhds {f g : (Fin 2 → ℝ) → OneFormVal 𝔤}
    {z : Fin 2 → ℝ} (h : f =ᶠ[𝓝 z] g) (j : Fin 2) :
    planePartialV j f z = planePartialV j g z := by
  have hSingle : Continuous (fun r : ℝ => (Pi.single j r : Fin 2 → ℝ)) :=
    continuous_pi fun i => by
      by_cases hi : i = j
      · subst i
        have hFun : (fun r : ℝ => (Pi.single j r : Fin 2 → ℝ) j) = id := by
          funext r
          simp only [Pi.single_eq_same, id]
        rw [hFun]
        exact continuous_id
      · simpa only [Pi.single_eq_of_ne hi] using
          (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have hLine : Tendsto (fun r : ℝ => z + Pi.single j r) (𝓝 0) (𝓝 z) := by
    have hCont : Continuous (fun r : ℝ => z + Pi.single j r) := continuous_const.add hSingle
    simpa only [Pi.single_zero, add_zero] using hCont.continuousAt (x := (0 : ℝ)).tendsto
  have hEq : (fun r => f (z + Pi.single j r)) =ᶠ[𝓝 0]
      (fun r => g (z + Pi.single j r)) := hLine.eventually h
  exact hEq.deriv_eq

/-- The cutoff commutator is unchanged when its column is replaced on a
neighborhood of the evaluation point. -/
private theorem cutoffTerm_congr_nhds (X : 𝔤 →ₗ[ℝ] 𝔤) (χ : (Fin 2 → ℝ) → ℝ)
    {f g : (Fin 2 → ℝ) → OneFormVal 𝔤} {z : Fin 2 → ℝ} (h : f =ᶠ[𝓝 z] g) :
    -(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j f z)
        - planeLap χ z • f z - planeAngularV χ z • diagBlock X (f z) =
      -(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j g z)
        - planeLap χ z • g z - planeAngularV χ z • diagBlock X (g z) := by
  simp_rw [planePartialV_congr_nhds h, h.self_of_nhds]

variable {n : ℕ} {V : Type*} [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The annular commutator bound for the actual localized time-zero Mehler
remainder (TeX L5946–5968). The column is the one in its forced equation,
with the localized one-form transport and curvature frozen at the basepoint. -/
theorem eventually_exists_localizedMehlerTimeZero_cutoffTerm_le
    (S : YMHSetting n 𝔤 V) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c : ℝ, 0 < c ∧ ∀ {M K : ℝ}, 0 ≤ M → 0 ≤ K → ∃ Ck : ℝ, 0 < Ck ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 → ∀ (y : Fin 2 → ℝ) {z : Fin 2 → ℝ},
          (∀ j, |z j| < Real.pi) → ρ ≤ ‖z‖ →
          ∀ (e : OneFormVal 𝔤) {ψ χ : (Fin 2 → ℝ) → ℝ},
          (∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) →
          (∀ j, |planePartial j χ z| ≤ M) → |planeLap χ z| ≤ M → |planeAngularV χ z| ≤ M →
          ∀ {a f : ℝ → ℝ}, (∀ t ∈ Icc 0 b, 0 ≤ a t) → (∀ t ∈ Icc 0 b, 0 ≤ f t) →
          IntervalIntegrable a volume 0 b → IntervalIntegrable f volume 0 b →
          IntervalIntegrable (fun t => f t ^ 2) volume 0 b →
          (∀ t ∈ Ioo 0 b, ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a t) →
          (∀ t ∈ Ioo 0 b, ∀ x l j, ‖curvature S (B t) x l j‖ ≤ f t) →
          let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
          let F := curvature S (B 0) (torusProj y) 0 1
          let X := S.bracket F
          (∀ u, ‖X u‖ ≤ K * ‖u‖) →
          let P := localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
            (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
              hB.1.continuousOn ψ y b
          let w (δ : Fin 2 → ℝ) :=
            (P (torusProj (y + δ))).adjoint
              (Proofs.curvatureKernelTimeZeroTrace q b (torusProj y) (torusProj (y + δ)) e) -
                stationaryMehlerF X (S.inner_bracket_left F) b δ e
          let Λ := gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
            (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1)
          let L := ‖S.bracket.toContinuousBilinearMap‖ *
            ((∫ t in (0 : ℝ)..b, a t) + Real.sqrt (∫ t in (0 : ℝ)..b, f t ^ 2))
          ENNReal.ofReal ‖-(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j w z)
              - planeLap χ z • w z - planeAngularV χ z • diagBlock X (w z)‖ ≤
            ENNReal.ofReal Ck * (Λ * (1 + ENNReal.ofReal L) + 1) *
              ENNReal.ofReal (b ^ k * Real.exp (-(c * ‖z‖ ^ 2 / b)) * ‖e‖) := by
  filter_upwards [Proofs.eventually_exists_timeZeroTrace_cutoffCommutator_le S k hρ] with C₀ h
  obtain ⟨c, hc, hC⟩ := h
  refine ⟨c, hc, ?_⟩
  intro M K hM hK
  obtain ⟨Ck, hCk, hAnnulus⟩ := hC hM hK
  refine ⟨Ck, hCk, ?_⟩
  intro T B hB q hq b hb hb₁ y z hz hρz e ψ χ hψ hχ₁ hχ₂ hχ₃ a f ha0 hf0 ha hf hf₂ hTime hCurv
    _ F X hX P w Λ L
  obtain ⟨K₀, hLim, hAnn⟩ := hAnnulus hB hq b hb hb₁
  let : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
  let P₀ (δ : Fin 2 → ℝ) :=
    transportAlongRay S.bracket S.inner_bracket_left hB.1.continuousOn y b δ 1
  let w₀ (δ : Fin 2 → ℝ) :=
    (WithLp.toLp 2 fun j => (P₀ δ).adjoint (K₀ (torusProj y) (torusProj (y + δ)) e j)) -
      stationaryMehlerF X (S.inner_bracket_left F) b δ e
  have hAdd : Continuous (fun δ : Fin 2 → ℝ => y + δ) := continuous_const.add continuous_id
  have hProj : Continuous (fun δ : Fin 2 → ℝ => torusProj (y + δ)) :=
    torusProj_isOpenQuotientMap.continuous.comp hAdd
  have hNear : w =ᶠ[𝓝 z] w₀ := by
    filter_upwards [hAdd.continuousAt.tendsto.eventually (eventually_centredCellLift_torusProj hz),
      hProj.continuousAt.tendsto.eventually hψ] with δ hCell hLocal
    have hCell' : centredCellLift y (torusProj (y + δ)) - y = δ := by
      rw [hCell, add_sub_cancel_left]
    have hψ' : ψ δ = 1 := by simpa only [hCell'] using hLocal
    have hb' : b ∈ Icc 0 (T - 0) := by simpa only [sub_zero] using Ioc_subset_Icc_self hb
    simp only [w, w₀, P, localizedRayTransportOperator, hCell', hψ', one_smul,
      Proofs.curvatureKernelTimeZeroTrace_eq_of_tendsto (hLim (torusProj y) (torusProj (y + δ)))]
    congr 1
    apply PiLp.ext
    intro j
    exact adjoint_transportAlongRay_oneFormDiagonalAction_apply S.bracket S.inner_bracket_left
      hB.1.continuousOn y δ hb' (by simp : (1 : ℝ) ∈ Icc 0 1) _ j
  rw [cutoffTerm_congr_nhds X χ hNear]
  exact hAnn y hz hρz e (S.inner_bracket_left F) hX hχ₁ hχ₂ hχ₃ ha0 hf0 ha hf hf₂ hTime hCurv

end YangMillsGlobal

end
