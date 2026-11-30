/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.OperatorColumnLaplacian

import YangMillsGlobal.Heat.InverseRayTransportDerivatives
import YangMillsGlobal.Heat.RadialTransport
import YangMillsGlobal.Heat.StationaryMehlerTransportCoefficients

/-! # Displacement gain in the time derivative of the Mehler transport -/

public section

open Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The time derivative of the localized endpoint transport gains one power of
the displacement on the cutoff plateau. Contracting the spatial derivatives
in the radial direction cancels the spatial curvature (TeX L5817, L5839–5857). -/
theorem norm_adjoint_comp_deriv_localizedRayTransportOperator_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (u : 𝔤) (v w : E), inner ℝ (act u v) w = -inner ℝ v (act u w))
    (hBracket : ∀ u v, act.toContinuousBilinearMap (S.bracket u v) =
      (act.toContinuousBilinearMap u).comp (act.toContinuousBilinearMap v) -
        (act.toContinuousBilinearMap v).comp (act.toContinuousBilinearMap u))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc s T ×ˢ univ)) (y δ : Fin 2 → ℝ) {lag : ℝ}
    (hlag : lag ∈ Ioo 0 (T - s)) (hδ : ∀ i, |δ i| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ψ δ = 1) {a : ℝ}
    (hTime : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun r => B r x) t j‖ ≤ a) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P (r : ℝ) := localizedRayTransportOperator act hSkew hB.continuousOn
      ψ y r (torusProj (y + δ))
    ‖(P lag).adjoint.comp (deriv P lag)‖ ≤
      ‖act.toContinuousBilinearMap‖ * (∑ i : Fin 2, |δ i|) * a / 2 := by
  intro _ P
  let Q (z : ℝ × (Fin 2 → ℝ)) := transportAlongRay act hSkew hB.continuousOn y z.1 z.2 1
  let R := Q (lag, δ)
  let DP := fderiv ℝ Q (lag, δ)
  let J (j : Fin 2) := actualRayCurvatureIntegral act S.bracket.toContinuousBilinearMap
    hSkew hB.continuousOn y lag j δ
  have hCell : centredCellLift y (torusProj (y + δ)) - y = δ := by
    rw [(eventually_centredCellLift_torusProj hδ).self_of_nhds, add_sub_cancel_left]
  have hP : P = fun r => Q (r, δ) := by
    funext r
    simp only [P, Q, localizedRayTransportOperator, hCell, hψ, one_smul]
  have hMem : (lag, δ) ∈ Ioo 0 (T - s) ×ˢ (univ : Set (Fin 2 → ℝ)) :=
    ⟨hlag, mem_univ _⟩
  have hQ : HasFDerivAt Q DP (lag, δ) :=
    (((contDiffOn_transportAlongRay act hSkew hB y).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hMem)).differentiableAt (by simp)).hasFDerivAt
  have hLine : HasDerivAt (fun r => (r, δ)) (1, 0) lag :=
    (hasDerivAt_id lag).prodMk (hasDerivAt_const lag δ)
  have hDeriv : deriv P lag = DP (1, 0) := by
    rw [hP]
    exact (hQ.comp_hasDerivAt_of_eq lag hLine rfl).deriv
  have hsT : s < T := sub_pos.mp (hlag.1.trans hlag.2)
  have htc := Ioo_subset_Icc_self hlag
  have hSpace (j : Fin 2) :
      DP (0, Pi.single j 1) +
        (act.toContinuousBilinearMap (B (s + lag) (torusProj (y + δ)) j)).comp R =
          R.comp (J j) := by
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ × (Fin 2 → ℝ) :=
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
    have hLine : HasFDerivAt (fun w : Fin 2 → ℝ => (lag, w)) L δ :=
      (hasFDerivAt_const lag δ).prodMk (hasFDerivAt_id δ)
    have hDiff : HasFDerivAt (fun w => Q (lag, w)) (DP.comp L) δ :=
      hQ.comp δ hLine
    have h := (covD_transportAlongRay_adjoint_eq_neg_curvatureIntegral act
      S.bracket.toContinuousBilinearMap hSkew hBracket hB y hsT htc δ j).2.1
    change fderiv ℝ (fun w => Q (lag, w)) δ (Pi.single j 1) + _ = _ at h
    simpa only [hDiff.fderiv, ContinuousLinearMap.comp_apply, L,
      ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply]
      using h
  have hRad : lag • DP (1, 0) + R.comp (∑ j : Fin 2, δ j • J j) = 0 := by
    have h := transportAlongRay_radial_covariant_sum_eq_zero act hSkew hB y δ hlag
    change lag • DP (1, 0) + ∑ j : Fin 2, δ j •
      (DP (0, Pi.single j 1) +
        (act.toContinuousBilinearMap (B (s + lag) (torusProj (y + δ)) j)).comp R) = 0 at h
    simpa only [hSpace, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_smul] using h
  have hInv : R.adjoint.comp R = ContinuousLinearMap.id ℝ E :=
    (transportAlongRay_adjoint_inverse act hSkew hB.continuousOn y δ htc
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).1
  have hSum : lag • (R.adjoint.comp (DP (1, 0))) = -(∑ j : Fin 2, δ j • J j) := by
    have h := congrArg (fun F : E →L[ℝ] E => R.adjoint.comp F) hRad
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ← ContinuousLinearMap.comp_assoc, hInv, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hNorm := congrArg norm hSum
  rw [norm_smul, Real.norm_of_nonneg hlag.1.le, norm_neg] at hNorm
  have hBound := norm_sum_smul_actualRayCurvatureIntegral_radial_le S act hSkew hB y hlag δ hTime
  have hEndpoint : P lag = R := congrFun hP lag
  rw [hEndpoint, hDeriv]
  apply (mul_le_mul_iff_right₀ hlag.1).mp
  calc
    lag * ‖R.adjoint.comp (DP (1, 0))‖ = ‖∑ j : Fin 2, δ j • J j‖ := hNorm
    _ ≤ ‖act.toContinuousBilinearMap‖ * lag * (∑ i : Fin 2, |δ i|) * a / 2 := hBound
    _ = lag * (‖act.toContinuousBilinearMap‖ * (∑ i : Fin 2, |δ i|) * a / 2) := by ring

end YangMillsGlobal

end
