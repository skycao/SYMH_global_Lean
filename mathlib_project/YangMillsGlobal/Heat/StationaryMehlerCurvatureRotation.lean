/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerLocalizedRemainderRegularity

import YangMillsGlobal.Heat.OneFormRayTransportComponents
import YangMillsGlobal.Heat.StationaryComparison
import YangMillsGlobal.Heat.StationaryMehlerTransportCoefficients
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Cancellation of the curvature rotation in the actual Mehler forcing -/

public section

open Filter Set
open scoped Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem adjoint_curvAct_transport_eq_rotBlock_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkewAct : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ}
    (hB : ContinuousOn (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 (T - 0)) (y δ : Fin 2 → ℝ)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (u : OneFormVal E) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let P := transportAlongRay (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hSkewAct) hB y t δ 1
    let p := transportAlongRay act hSkewAct hB y t δ 1
    let X := act.toContinuousBilinearMap (curvature S A x 0 1)
    P.adjoint (curvAct S act A x (P u)) =
      rotBlock (p.adjoint.comp (X.comp p)).toLinearMap u := by
  intro _ P p X
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [curvAct_eq_rotBlock]
  apply PiLp.ext
  intro i
  change (transportAlongRay (oneFormDiagonalAction act)
    (oneFormDiagonalAction_inner_skew act hSkewAct) hB y t δ 1).adjoint
      (rotBlock (act (curvature S A x 0 1)) (P u)) i = _
  rw [adjoint_transportAlongRay_oneFormDiagonalAction_apply act hSkewAct
    hB y δ ht hOne]
  have hP (j : Fin 2) : P u j = p (u j) :=
    transportAlongRay_oneFormDiagonalAction_apply act hSkewAct
      hB y δ ht hOne u j
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · rw [rotBlock_apply_zero, hP 1, rotBlock_apply_zero]
    rfl
  · rw [rotBlock_apply_one, hP 0, map_neg, rotBlock_apply_one]
    rfl

/-- The curvature potential and frozen rotation in the actual localized
forcing cancel up to the transported curvature difference (TeX L5798 and L5955). -/
theorem norm_localizedMehler_curvature_sub_rotation_le_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkewAct : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ} (hB : IsYMFlowOn S (Icc 0 T) B)
    (ht : t ∈ Ioo 0 T) (y δ : Fin 2 → ℝ) (hδ : ∀ j, |δ j| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ψ δ = 1) {b c : ℝ}
    (hTime : ∀ r ∈ Ioc 0 t, ∀ x, ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ b)
    (hSpace : ∀ r ∈ Ioc 0 t, ∀ x j,
      ‖covD S.bracket (B r) j (fun z => curvature S (B r) z 0 1) x‖ ≤ c)
    (Q : OneFormVal E) :
    let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
    let x := torusProj (y + δ)
    let P := localizedRayTransportOperator (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hSkewAct)
        hB.1.continuousOn ψ y t x
    let u := P.adjoint Q
    let X := act (curvature S (B 0) (torusProj y) 0 1)
    ‖(2 : ℝ) • P.adjoint (curvAct S act (B t) x Q) - (2 : ℝ) • rotBlock X u‖ ≤
      2 * ‖act.toContinuousBilinearMap‖ * (t * b + (∑ j : Fin 2, |δ j|) * c) * ‖u‖ := by
  intro _ x P u X
  let ρ := act.toContinuousBilinearMap
  let F₀ := curvature S (B 0) (torusProj y) 0 1
  let p := transportAlongRay act hSkewAct hB.1.continuousOn y t δ 1
  let Y := p.adjoint.comp ((ρ (curvature S (B t) x 0 1)).comp p)
  have htc : t ∈ Icc 0 (T - 0) := ⟨ht.1.le, by simpa using ht.2.le⟩
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hCell : centredCellLift y x - y = δ := by
    change centredCellLift y (torusProj (y + δ)) - y = δ
    rw [(eventually_centredCellLift_torusProj hδ).self_of_nhds, add_sub_cancel_left]
  have hP : P = transportAlongRay (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hSkewAct)
        hB.1.continuousOn y t δ 1 := by
    simp only [P, localizedRayTransportOperator, hCell, hψ, one_smul]
  have hQ : P u = Q := by
    change P (P.adjoint Q) = Q
    rw [hP]
    exact DFunLike.congr_fun (transportAlongRay_adjoint_inverse (oneFormDiagonalAction act)
      (oneFormDiagonalAction_inner_skew act hSkewAct)
      hB.1.continuousOn y δ htc hOne).2 Q
  have hCurv : P.adjoint (curvAct S act (B t) x Q) = rotBlock Y.toLinearMap u := by
    rw [← hQ, hP]
    exact adjoint_curvAct_transport_eq_rotBlock_of_skewAction
      S act hSkewAct hB.1.continuousOn htc y δ (B t) x u
  have hSub : rotBlock Y.toLinearMap u - rotBlock X u = rotBlock (Y - ρ F₀).toLinearMap u := by
    apply PiLp.ext
    intro j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · rfl
    · change -Y (u 0) - -X (u 0) = -(Y (u 0) - X (u 0))
      abel
  have hBracket (a b : 𝔤) : ρ (S.bracket a b) = (ρ a).comp (ρ b) - (ρ b).comp (ρ a) := by
    apply ContinuousLinearMap.ext
    intro w
    exact hLie a b w
  have hY : ‖Y - ρ F₀‖ ≤ ‖ρ‖ * (t * b + (∑ j : Fin 2, |δ j|) * c) := by
    simpa only [Y, ρ, F₀, x, p, one_mul, one_smul, zero_add] using
      norm_conj_curvature01_alongRay_sub_le S act hSkewAct hBracket
        hB.1 y (show t ∈ Ioo 0 (T - 0) from by simpa using ht) δ hOne
        (by simpa only [zero_add] using hTime) (by simpa only [zero_add] using hSpace)
  have hNorm : ‖rotBlock (Y - ρ F₀).toLinearMap u‖ ≤ ‖Y - ρ F₀‖ * ‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
    rw [mul_pow]
    exact norm_sq_rotBlock_le (fun v => (Y - ρ F₀).le_opNorm v) u
  rw [hCurv, ← smul_sub, hSub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left (hNorm.trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _)))
    zero_le_two).trans_eq (by dsimp only [ρ]; ring)

end SkewAction

/-- The curvature potential and frozen rotation in the actual localized
forcing cancel up to the transported curvature difference (TeX L5798 and L5955). -/
theorem norm_localizedMehler_curvature_sub_rotation_le (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ} (hB : IsYMFlowOn S (Icc 0 T) B)
    (ht : t ∈ Ioo 0 T) (y δ : Fin 2 → ℝ) (hδ : ∀ j, |δ j| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ψ δ = 1) {b c : ℝ}
    (hTime : ∀ r ∈ Ioc 0 t, ∀ x, ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ b)
    (hSpace : ∀ r ∈ Ioc 0 t, ∀ x j,
      ‖covD S.bracket (B r) j (fun z => curvature S (B r) z 0 1) x‖ ≤ c)
    (Q : OneFormVal 𝔤) :
    let _ : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
    let x := torusProj (y + δ)
    let P := localizedRayTransportOperator (oneFormDiagonalAction S.bracket)
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
        hB.1.continuousOn ψ y t x
    let u := P.adjoint Q
    let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
    ‖(2 : ℝ) • P.adjoint (curvAct S S.bracket (B t) x Q) - (2 : ℝ) • rotBlock X u‖ ≤
      2 * ‖S.bracket.toContinuousBilinearMap‖ * (t * b + (∑ j : Fin 2, |δ j|) * c) * ‖u‖ := by
  exact norm_localizedMehler_curvature_sub_rotation_le_of_skewAction
    S S.bracket S.inner_bracket_left S.bracket_act hB ht y δ hδ hψ hTime hSpace Q

end YangMillsGlobal

end
