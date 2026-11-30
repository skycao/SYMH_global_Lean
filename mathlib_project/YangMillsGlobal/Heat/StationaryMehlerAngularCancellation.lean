/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.MehlerModel
public import YangMillsGlobal.Heat.OperatorColumnLaplacian
public import YangMillsGlobal.YMFlow.Bracket

import YangMillsGlobal.Heat.StationaryMehlerTransportCoefficients
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Curvature2d

/-! # The first-order cancellation in the actual Mehler forcing -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem twice_sum_halfCurvature_apply_of_action
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (δ : Fin 2 → ℝ)
    (w : Fin 2 → OneFormVal E) :
    (2 : ℝ) • ∑ j : Fin 2, ((1 / 2 : ℝ) •
        (oneFormDiagonalAction act).toContinuousBilinearMap
          (∑ i : Fin 2, δ i • curvature S A x i j)) (w j) =
      diagBlock (act (curvature S A x 0 1)) ((-δ 1) • w 0 + δ 0 • w 1) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, curvature_self S A x 0,
    curvature_self S A x 1, curvature_swap S A x 0 1, smul_zero, smul_zero, zero_add, add_zero]
  simp only [smul_apply, ← smul_add, smul_smul]
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  apply PiLp.ext
  intro i
  simp only [LinearMap.toContinuousBilinearMap_apply, PiLp.add_apply, diagBlock_apply,
    PiLp.smul_apply]
  change act (δ 1 • -curvature S A x 0 1) (w 0 i) +
      act (δ 0 • curvature S A x 0 1) (w 1 i) =
    act (curvature S A x 0 1) ((-δ 1) • w 0 i + δ 0 • w 1 i)
  simp [smul_neg, map_add, map_smul]

/-- On the cutoff plateau, subtracting the frozen angular action from the exact
first-order coefficient leaves the error of the actual ray curvature integrals.
Use the two Cartesian partials for `w` to obtain the angular term in TeX L5798–5835. -/
theorem norm_localizedMehler_firstOrder_sub_angular_le_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkewAct : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ} (hB : IsYMFlowOn S (Icc 0 T) B)
    (ht : t ∈ Ioo 0 T) (y δ : Fin 2 → ℝ) (hδ : ∀ j, |δ j| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ) {ρ : ℝ} (hρ : ρ < Real.pi)
    (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {a b c : ℝ}
    (hBt : ∀ r ∈ Ioc 0 t, ∀ x j, ‖deriv (fun s => B s x) r j‖ ≤ a)
    (hTime : ∀ r ∈ Ioc 0 t, ∀ x, ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ b)
    (hSpace : ∀ r ∈ Ioc 0 t, ∀ x j,
      ‖covD S.bracket (B r) j (fun z => curvature S (B r) z 0 1) x‖ ≤ c)
    (w : Fin 2 → OneFormVal E) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hSkewAct) hB.1.continuousOn ψ y t
    let θ := torusProj (y + δ)
    let X := act (curvature S (B 0) (torusProj y) 0 1)
    let d := ∑ i : Fin 2, |δ i|
    ‖(2 : ℝ) • ∑ j : Fin 2, (P θ).adjoint (covD (leftOperatorAct D) (B t) j P θ (w j))
        - diagBlock X ((-δ 1) • w 0 + δ 0 • w 1)‖ ≤
      ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (E := 𝔤)
        (F := OneFormVal E →L[ℝ] OneFormVal E) D.toContinuousBilinearMap *
        (t * a + 2 * (t * d * b + d ^ 2 * c) / 3) *
        (‖w 0‖ + ‖w 1‖) := by
  intro _ D P θ X d
  let hSkew := oneFormDiagonalAction_inner_skew act hSkewAct
  let R := transportAlongRay D hSkew hB.1.continuousOn y t δ 1
  let I (j : Fin 2) := actualRayCurvatureIntegral D S.bracket.toContinuousBilinearMap
    hSkew hB.1.continuousOn y t j δ
  let M (j : Fin 2) := (1 / 2 : ℝ) • D.toContinuousBilinearMap
    (∑ i : Fin 2, δ i • curvature S (B 0) (torusProj y) i j)
  let K := ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (E := 𝔤)
    (F := OneFormVal E →L[ℝ] OneFormVal E) D.toContinuousBilinearMap *
    (t * a / 2 + (t * d * b + d ^ 2 * c) / 3)
  have hBracket (u v : 𝔤) :
      D.toContinuousBilinearMap (S.bracket u v) =
        (D.toContinuousBilinearMap u).comp (D.toContinuousBilinearMap v) -
          (D.toContinuousBilinearMap v).comp (D.toContinuousBilinearMap u) := by
    apply ContinuousLinearMap.ext
    intro e
    apply PiLp.ext
    intro j
    exact hLie u v (e j)
  have ht' : t ∈ Ioo 0 (T - 0) := by simpa using ht
  have htc := Ioo_subset_Icc_self ht'
  have hT : 0 < T := ht.1.trans ht.2
  have hPspace : Differentiable ℝ (P ∘ torusProj) :=
    ((contDiffOn_localizedRayTransportOperator D hSkew hB.1 y hψs hρ hψρ).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht', mem_univ _⟩)).differentiable (by simp)
  have hCell : centredCellLift y θ - y = δ := by
    change centredCellLift y (torusProj (y + δ)) - y = δ
    rw [(eventually_centredCellLift_torusProj hδ).self_of_nhds, add_sub_cancel_left]
  have hP : P θ = R := by
    simp only [P, R, localizedRayTransportOperator, hCell, hψ.self_of_nhds, one_smul]
  have hActual (j : Fin 2) :
      (P θ).adjoint (covD (leftOperatorAct D) (B t) j P θ (w j)) = I j (w j) := by
    have hColumn : (fun x => P x (w j)) =
        localizedRayTransportField D hSkew hB.1.continuousOn ψ y t (w j) := by
      funext x
      simp only [P, localizedRayTransportOperator, localizedRayTransportField, smul_apply]
    have hField :
        covD D (B t) j (localizedRayTransportField D hSkew hB.1.continuousOn ψ y t (w j)) θ =
          R (I j (w j)) := by
      simpa only [θ, R, I, add_sub_cancel_left, zero_add] using
        (covD_localizedRayTransportField_eventuallyEq_curvatureIntegral D
          S.bracket.toContinuousBilinearMap hSkew hBracket hB.1 y hT htc j (w j) hδ hψ).self_of_nhds
    rw [covD_leftOperatorAct_apply D (B t) hPspace, hColumn, hField, hP]
    exact DFunLike.congr_fun
      (transportAlongRay_adjoint_inverse D hSkew hB.1.continuousOn y δ htc
        (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).1 (I j (w j))
  have hModel : (2 : ℝ) • ∑ j : Fin 2, M j (w j) =
      diagBlock X ((-δ 1) • w 0 + δ 0 • w 1) :=
    twice_sum_halfCurvature_apply_of_action S act (B 0) (torusProj y) δ w
  have hCoeff (j : Fin 2) : ‖I j - M j‖ ≤ K := by
    simpa only [I, M, K, d, zero_add, ContinuousLinearMap.norm_def,
      ContinuousLinearMap.opNorm] using
      norm_actualRayCurvatureIntegral_sub_halfCurvature_le S D hSkew hBracket hB.1 y ht' δ j
        (by simpa only [zero_add] using fun r hr x => hBt r hr x j)
        (by simpa only [zero_add] using hTime) (by simpa only [zero_add] using hSpace)
  have hApply (j : Fin 2) : ‖(I j - M j) (w j)‖ ≤ K * ‖w j‖ :=
    ((I j - M j).le_opNorm (w j)).trans (mul_le_mul_of_nonneg_right (hCoeff j) (norm_nonneg _))
  rw [Finset.sum_congr rfl (fun j _ => hActual j), ← hModel, ← smul_sub, ← Finset.sum_sub_distrib]
  simp only [← sub_apply, Fin.sum_univ_two, norm_smul,
    Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two)]
  calc
    _ ≤ 2 * (‖(I 0 - M 0) (w 0)‖ + ‖(I 1 - M 1) (w 1)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two
    _ ≤ 2 * (K * ‖w 0‖ + K * ‖w 1‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (hApply 0) (hApply 1)) zero_le_two
    _ = _ := by dsimp only [K]; ring

end SkewAction

/-- On the cutoff plateau, subtracting the frozen angular action from the exact
first-order coefficient leaves the error of the actual ray curvature integrals.
Use the two Cartesian partials for `w` to obtain the angular term in TeX L5798–5835. -/
theorem norm_localizedMehler_firstOrder_sub_angular_le (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {T t : ℝ} (hB : IsYMFlowOn S (Icc 0 T) B)
    (ht : t ∈ Ioo 0 T) (y δ : Fin 2 → ℝ) (hδ : ∀ j, |δ j| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψs : ContDiff ℝ (⊤ : ℕ∞) ψ) {ρ : ℝ} (hρ : ρ < Real.pi)
    (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) (hψ : ∀ᶠ z in 𝓝 δ, ψ z = 1)
    {a b c : ℝ}
    (hBt : ∀ r ∈ Ioc 0 t, ∀ x j, ‖deriv (fun s => B s x) r j‖ ≤ a)
    (hTime : ∀ r ∈ Ioc 0 t, ∀ x, ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ b)
    (hSpace : ∀ r ∈ Ioc 0 t, ∀ x j,
      ‖covD S.bracket (B r) j (fun z => curvature S (B r) z 0 1) x‖ ≤ c)
    (w : Fin 2 → OneFormVal 𝔤) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let D := oneFormDiagonalAction S.bracket
    let P := localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y t
    let θ := torusProj (y + δ)
    let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
    let d := ∑ i : Fin 2, |δ i|
    ‖(2 : ℝ) • ∑ j : Fin 2, (P θ).adjoint (covD (leftOperatorAct D) (B t) j P θ (w j))
        - diagBlock X ((-δ 1) • w 0 + δ 0 • w 1)‖ ≤
      ‖D.toContinuousBilinearMap‖ * (t * a + 2 * (t * d * b + d ^ 2 * c) / 3) *
        (‖w 0‖ + ‖w 1‖) := by
  exact norm_localizedMehler_firstOrder_sub_angular_le_of_skewAction
    S S.bracket S.inner_bracket_left S.bracket_act hB ht y δ hδ hψs hρ hψρ hψ hBt hTime hSpace w

end YangMillsGlobal

end
