/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.OperatorColumnLaplacian

import YangMillsGlobal.Heat.StationaryMehlerHessian
import YangMillsGlobal.Heat.StationaryMehlerTimeDerivativeBound

/-! # Comparison of the zeroth-order transport coefficient with the stationary square -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem covLap_leftOperatorAct_apply_const
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    {P : Torus2 → E →L[ℝ] E} (hP : ContDiff ℝ 2 (P ∘ torusProj))
    (x : Torus2) (e : E) :
    covLap (leftOperatorAct act) A P x e = covLap act A (fun y => P y e) x := by
  have hPart (j : Fin 2) : torusPartial j (fun _ : Torus2 => e) = 0 := by
    funext y
    simp only [torusPartial, deriv_const, Pi.zero_apply]
  have hLap : flatLap (fun _ : Torus2 => e) x = 0 := by
    simp only [flatLap, torusPartial, deriv_const, Finset.sum_const_zero]
  have h := covLap_operator_apply act hA hP (v := fun _ : Torus2 => e)
    (by simpa only [Function.comp_def] using (contDiff_const :
      ContDiff ℝ 2 (fun _ : Fin 2 → ℝ => e))) x
  simpa only [hPart, Pi.zero_apply, map_zero, Finset.sum_const_zero, smul_zero, add_zero,
    hLap] using h.symm

/-- Compare the combined time derivative and covariant Laplacian of the actual
localized transport with the stationary square on the cutoff plateau.
This is the zeroth-order term from differentiating the frame in TeX L5946–5955. -/
theorem norm_adjoint_apply_timeDerivative_sub_covLap_add_stationarySquare_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ (x : 𝔤) (u v : E), inner ℝ (act x u) v = -inner ℝ u (act x v))
    (hBracket : ∀ x y, act.toContinuousBilinearMap (S.bracket x y) =
      (act.toContinuousBilinearMap x).comp (act.toContinuousBilinearMap y) -
        (act.toContinuousBilinearMap y).comp (act.toContinuousBilinearMap x))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s T : ℝ} (hYM : IsYMFlowOn S (Icc s T) B)
    (y : Fin 2 → ℝ) {lag : ℝ} (hlag : lag ∈ Ioo 0 (T - s)) (e : E)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {R : ℝ} (hR : R < Real.pi) (hψR : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ R})
    {δ : Fin 2 → ℝ} (hδ : ∀ i, |δ i| < Real.pi) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {a b c : ℝ}
    (hBt : ∀ t ∈ Ioc s (s + lag), ∀ x j, ‖deriv (fun u => B u x) t j‖ ≤ a)
    (hFt : ∀ t ∈ Ioc s (s + lag), ∀ x,
      ‖deriv (fun u => curvature S (B u) x 0 1) t‖ ≤ b)
    (hFx : ∀ t ∈ Ioc s (s + lag), ∀ x j,
      ‖covD S.bracket (B t) j (fun z => curvature S (B t) z 0 1) x‖ ≤ c) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let ρ := act.toContinuousBilinearMap
    let d := ∑ i : Fin 2, |δ i|
    let X := ρ (curvature S (B s) (torusProj y) 0 1)
    let Z := lag * d * b + d ^ 2 * c
    let A := ‖ρ‖ * (lag * a + Z)
    let D := ‖ρ‖ * (lag * a / 2 + Z / 3)
    let m := d * ‖X‖
    let P (r : ℝ) := localizedRayTransportOperator act hSkew hYM.1.continuousOn ψ y r
    let θ := torusProj (y + δ)
    ‖(P lag θ).adjoint
        ((deriv (fun r => P r θ) lag - covLap (leftOperatorAct act) (B (s + lag)) (P lag) θ) e) +
        ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X (X e)‖ ≤
      (‖ρ‖ * d * a / 2 + 2 * D * (m + D) +
        (4 * A * (D + m / 2) + 4 * m * D + ‖ρ‖ * d * a) / 3) * ‖e‖ := by
  intro _ ρ d X Z A D m P θ
  have hLagT : s + lag ∈ Icc s T :=
    ⟨le_add_of_nonneg_right hlag.1.le, by linarith [hlag.2]⟩
  have hBspace : ContDiff ℝ 1 (B (s + lag) ∘ torusProj) :=
    (hYM.1.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨hLagT, mem_univ _⟩)).of_le (by simp)
  have hPspace : ContDiff ℝ 2 (P lag ∘ torusProj) :=
    ((contDiffOn_localizedRayTransportOperator act hSkew hYM.1 y hψs hR hψR).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨hlag, mem_univ _⟩)).of_le (by simp)
  have hCell : centredCellLift y θ - y = δ := by
    change centredCellLift y (torusProj (y + δ)) - y = δ
    rw [(eventually_centredCellLift_torusProj hδ).self_of_nhds, add_sub_cancel_left]
  have hP : P lag θ = transportAlongRay act hSkew hYM.1.continuousOn y lag δ 1 := by
    simp only [P, localizedRayTransportOperator, hCell, hψ.self_of_nhds, one_smul]
  have hColumn : (fun x => P lag x e) =
      localizedRayTransportField act hSkew hYM.1.continuousOn ψ y lag e := by
    funext x
    simp only [P, localizedRayTransportOperator, localizedRayTransportField, smul_apply]
  let U := (P lag θ).adjoint.comp (deriv (fun r => P r θ) lag)
  let L := (P lag θ).adjoint (covLap (leftOperatorAct act) (B (s + lag)) (P lag) θ e)
  let M := ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X (X e)
  have hTime : ‖U e‖ ≤ (‖ρ‖ * d * a / 2) * ‖e‖ :=
    (U.le_opNorm e).trans (mul_le_mul_of_nonneg_right
      (norm_adjoint_comp_deriv_localizedRayTransportOperator_le S act hSkew hBracket
        hYM.1 y δ hlag hδ hψ.self_of_nhds hBt) (norm_nonneg _))
  have hLap : ‖L - M‖ ≤
      (2 * D * (m + D) + (4 * A * (D + m / 2) + 4 * m * D + ‖ρ‖ * d * a) / 3) * ‖e‖ := by
    dsimp only [L]
    rw [covLap_leftOperatorAct_apply_const act hBspace hPspace, hP, hColumn]
    exact norm_adjoint_apply_covLap_localizedRayTransportField_sub_stationarySquare_le
      S act hSkew hBracket hYM y hlag e hδ hψ hBt hFt hFx
  have hSplit :
      (P lag θ).adjoint
          ((deriv (fun r => P r θ) lag - covLap (leftOperatorAct act) (B (s + lag)) (P lag) θ) e) +
          ((δ 0 ^ 2 + δ 1 ^ 2) / 4) • X (X e) = U e - (L - M) := by
    simp only [U, L, M, sub_apply, map_sub, ContinuousLinearMap.comp_apply, sub_sub_eq_add_sub]
    abel
  rw [hSplit]
  exact ((norm_sub_le _ _).trans (add_le_add hTime hLap)).trans_eq (by ring)

end YangMillsGlobal

end
