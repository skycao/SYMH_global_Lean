/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerUniformLocalizedColumn

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.LocalizedRayTransport
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Uniform annular bound for the localized Mehler cutoff commutator -/

public section

open Filter Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

private theorem exp_neg_norm_sq_le_planeSq {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (z : Fin 2 → ℝ) :
    Real.exp (-(a * ‖z‖ ^ 2 / t)) ≤ Real.exp (-(a / 2 * planeSq z / t)) := by
  have h (j : Fin 2) : z j ^ 2 ≤ ‖z‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg (z j)) (norm_le_pi_norm z j) 2
  have hPlane : planeSq z ≤ 2 * ‖z‖ ^ 2 := by
    unfold planeSq
    linarith only [h 0, h 1]
  apply Real.exp_le_exp.mpr
  refine neg_le_neg (div_le_div_of_nonneg_right ?_ ht.le)
  calc
    a / 2 * planeSq z ≤ a / 2 * (2 * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hPlane (div_nonneg ha zero_le_two)
    _ = _ := by ring

private theorem norm_cutoffCommutator_le_of_profile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : E →ₗ[ℝ] E} {K M : ℝ}
    (hK : 0 ≤ K) (hX : ∀ u : E, ‖X u‖ ≤ K * ‖u‖) (hM : 0 ≤ M)
    {χ : (Fin 2 → ℝ) → ℝ} {w : (Fin 2 → ℝ) → OneFormVal E} {z : Fin 2 → ℝ}
    (hχ₁ : ∀ j, |planePartial j χ z| ≤ M) (hχ₂ : |planeLap χ z| ≤ M)
    (hχ₃ : |planeAngularV χ z| ≤ M) {p₀ p₁ Y : ℝ}
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hY : 0 ≤ Y)
    (h₀ : ‖w z‖ ≤ p₀ * Y) (h₁ : ∀ j, ‖planePartialV j w z‖ ≤ p₁ * Y) :
    ‖-(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j w z)
        - planeLap χ z • w z - planeAngularV χ z • diagBlock X (w z)‖ ≤
      (4 * M * p₁ + M * (1 + K) * p₀) * Y := by
  have h₀' : ENNReal.ofReal ‖w z‖ ≤ ENNReal.ofReal p₀ * ENNReal.ofReal Y := by
    rw [← ENNReal.ofReal_mul hp₀]
    exact ENNReal.ofReal_le_ofReal h₀
  have h₁' (j : Fin 2) :
      ENNReal.ofReal ‖planePartialV j w z‖ ≤ ENNReal.ofReal p₁ * ENNReal.ofReal Y := by
    rw [← ENNReal.ofReal_mul hp₁]
    exact ENNReal.ofReal_le_ofReal (h₁ j)
  have hp : 0 ≤ 4 * M * p₁ + M * (1 + K) * p₀ := by positivity
  have h := ofReal_norm_cutoffCommutator_le hK hX hM hχ₁ hχ₂ hχ₃ hp₀ hp₁ h₀' h₁'
  rw [← ENNReal.ofReal_mul hp] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp hY)).mp h

private theorem stationaryMehler_cutoff_profile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : E →ₗ[ℝ] E}
    (hX : ∀ u v : E, inner ℝ (X u) v = -inner ℝ u (X v))
    {K t α : ℝ} (hK : 0 ≤ K) (hXK : ∀ u, ‖X u‖ ≤ K * ‖u‖)
    (ht : 0 < t) (hα : α ≤ 1 / 4) {z : Fin 2 → ℝ} (hz : ∀ j, |z j| < Real.pi)
    (e : OneFormVal E) :
    let E₀ := Real.exp (3 * K * t)
    let G := Real.exp (-(α * ‖z‖ ^ 2 / t))
    ‖stationaryMehlerF X hX t z e‖ ≤ E₀ * (t ^ (-1 : ℝ) * G * ‖e‖) ∧
      ∀ j : Fin 2, ‖planePartialV j (fun δ => stationaryMehlerF X hX t δ e) z‖ ≤
        2 * E₀ * (t ^ (-2 : ℝ) * G * ‖e‖) := by
  intro E₀ G
  have hαz : α * ‖z‖ ^ 2 ≤ (1 / 4) * planeSq z :=
    mul_le_mul hα (norm_sq_le_planeSq z) (sq_nonneg _) (by norm_num)
  have hRate : α * ‖z‖ ^ 2 / t ≤ (1 / (4 * t)) * planeSq z := calc
    _ ≤ (1 / 4) * planeSq z / t := div_le_div_of_nonneg_right hαz ht.le
    _ = _ := by ring
  have hInv : 1 / (4 * Real.pi * t) ≤ t⁻¹ := by
    rw [one_div]
    apply inv_anti₀ ht
    calc
      t = 1 * t := (one_mul _).symm
      _ ≤ 4 * Real.pi * t := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) ht.le
  have hKernel : mehlerKernel 0 t z ≤ t⁻¹ * G := by
    rw [mehlerKernel_zero]
    exact mul_le_mul hInv (Real.exp_le_exp.mpr (neg_le_neg hRate))
      (Real.exp_nonneg _) (inv_nonneg.mpr ht.le)
  have hKt : 0 ≤ K * t := mul_nonneg hK ht.le
  have hExp : Real.exp (2 * K * t) ≤ E₀ :=
    Real.exp_le_exp.mpr (by linarith only [hKt])
  have hInc : 1 + K * t ≤ Real.exp (K * t) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hE : Real.exp (K * t) * Real.exp (2 * K * t) = E₀ := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  refine ⟨?_, fun j => ?_⟩
  · calc
      ‖stationaryMehlerF X hX t z e‖ ≤ Real.exp (2 * K * t) * mehlerKernel 0 t z * ‖e‖ :=
        norm_stationaryMehlerF_apply_le hX ht z e hK hXK
      _ ≤ E₀ * (t⁻¹ * G) * ‖e‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hExp hKernel (mehlerKernel_pos 0 ht z).le (Real.exp_nonneg _))
          (norm_nonneg _)
      _ = E₀ * (t ^ (-1 : ℝ) * G * ‖e‖) := by rw [Real.rpow_neg_one]; ring
  · have hj : |z j| ≤ 4 := (hz j).le.trans Real.pi_le_four
    have hKm : 0 ≤ mehlerKernel 0 t z := (mehlerKernel_pos 0 ht z).le
    calc
      ‖planePartialV j (fun δ => stationaryMehlerF X hX t δ e) z‖ ≤
          (1 + K * t) / (2 * t) * |z j| *
            (Real.exp (2 * K * t) * mehlerKernel 0 t z) * ‖e‖ :=
        norm_planePartialV_stationaryMehlerF_le hX ht z j e hK hXK
      _ ≤ Real.exp (K * t) / (2 * t) * 4 *
            (Real.exp (2 * K * t) * (t⁻¹ * G)) * ‖e‖ := by
        gcongr
      _ = 2 * (Real.exp (K * t) * Real.exp (2 * K * t)) * (t⁻¹ ^ 2 * G * ‖e‖) := by ring
      _ = _ := by rw [hE, Real.rpow_neg ht.le, Real.rpow_two, inv_pow]

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem differentiableAt_localizedTimeZeroTraceColumn
    (S : YMHSetting n 𝔤 V) {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (ht : t ∈ Ioc 0 T)
    (y z : Fin 2 → ℝ) (hz : ∀ j, |z j| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ}
    (hψ : ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1)
    (e : OneFormVal 𝔤) :
    DifferentiableAt ℝ (localizedTimeZeroTraceColumn S hB (q := q) t y ψ e) z := by
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  let D := oneFormDiagonalAction S.bracket
  let hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
  let P (w : Fin 2 → ℝ) := transportAlongRay D hSkew hB.1.continuousOn y t w 1
  let Q (w : Fin 2 → ℝ) := curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + w)) e
  have hLag : t ∈ Icc 0 (T - 0) := by simpa only [sub_zero] using Ioc_subset_Icc_self ht
  have hPs : DifferentiableAt ℝ P z := by
    have hSlice : DifferentiableAt ℝ (fun w : Fin 2 → ℝ => (t, w)) z :=
      (differentiableAt_const t).prodMk differentiableAt_id
    rw [← differentiableWithinAt_univ]
    exact (differentiableWithinAt_transportAlongRay_lagWalls D hSkew hB.1 y
      (ht.1.trans_le ht.2) (p := (t, z)) hLag (r := 1) ⟨zero_le_one, le_rfl⟩).comp z
      hSlice.differentiableWithinAt
      (fun w _ => ⟨hLag, mem_univ w⟩)
  let adj : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →L[ℝ] OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : DifferentiableAt ℝ (fun w => adj (P w)) z := adj.differentiableAt.comp z hPs
  have hQ : DifferentiableAt ℝ Q z := by
    exact (((contDiff_curvatureKernelTimeZeroTrace S hB hq ht).comp
      (contDiff_const.prodMk (contDiff_const.add contDiff_id))).clm_apply
      (contDiff_const (c := e))).differentiable (by simp) z
  have hAdd : Continuous (fun w : Fin 2 → ℝ => y + w) := continuous_const.add continuous_id
  have hProj : Continuous (fun w : Fin 2 → ℝ => torusProj (y + w)) :=
    torusProj_isOpenQuotientMap.continuous.comp hAdd
  apply (hAdj.clm_apply hQ).congr_of_eventuallyEq
  filter_upwards [hAdd.continuousAt.tendsto.eventually (eventually_centredCellLift_torusProj hz),
    hProj.continuousAt.tendsto.eventually hψ] with w hCell hLocal
  have hCell' : centredCellLift y (torusProj (y + w)) - y = w := by
    rw [hCell, add_sub_cancel_left]
  have hψ' : ψ w = 1 := hCell' ▸ hLocal
  simp only [localizedTimeZeroTraceColumn, adj, D, P, Q,
    localizedRayTransportOperator, hCell', hψ', one_smul]
  rfl

private theorem planePartialV_sub_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v f : (Fin 2 → ℝ) → E} {z : Fin 2 → ℝ}
    (hv : DifferentiableAt ℝ v z) (hf : DifferentiableAt ℝ f z) (j : Fin 2) :
    planePartialV j (fun δ => v δ - f δ) z = planePartialV j v z - planePartialV j f z := by
  have hLine : DifferentiableAt ℝ (fun u : ℝ => z + Pi.single j u) 0 := by
    have h : (fun u : ℝ => z + Pi.single j u) = fun u => z + u • Pi.single j (1 : ℝ) := by
      funext u
      congr 1
      ext i
      by_cases hi : i = j <;> simp [hi]
    rw [h]
    exact (differentiableAt_id.smul_const _).const_add z
  have hZero : z + Pi.single j (0 : ℝ) = z := by simp
  have hV := (show DifferentiableAt ℝ v (z + Pi.single j (0 : ℝ)) from hZero.symm ▸ hv).comp 0 hLine
  have hF := (show DifferentiableAt ℝ f (z + Pi.single j (0 : ℝ)) from hZero.symm ▸ hf).comp 0 hLine
  exact (hV.hasDerivAt.sub hF.hasDerivAt).deriv

private theorem cutoff_curvature_prefactors_le {C₀ L T t Φ Υ a : ℝ}
    (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L) (ht : 0 ≤ t) (htT : t ≤ T) (hΦ : 0 ≤ Φ)
    (hΥ : 0 ≤ Υ) (ha : 0 ≤ a) :
    let F := Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)
    let H := Real.exp ((C₀ + 3 + 3 * L) * T * Φ) * (1 + T * Υ) * (1 + t * Υ)
    let D := 1 + L + L * a
    F ≤ 4 * H ∧ F * (1 + L * (t * Υ + a * t * Φ)) ≤ 4 * D * H ∧
      Real.exp (3 * (L * Φ) * t) ≤ H := by
  intro F H D
  have hT : 0 ≤ T := ht.trans htT
  have hx : 0 ≤ t * Υ := mul_nonneg ht hΥ
  have hy : 0 ≤ t * Φ := mul_nonneg ht hΦ
  have hTF : 0 ≤ T * Φ := mul_nonneg hT hΦ
  have hTU : 0 ≤ T * Υ := mul_nonneg hT hΥ
  have hLa : 0 ≤ L * a := mul_nonneg hL ha
  have hD₁ : 1 ≤ D := by dsimp only [D]; linarith only [hL, hLa]
  have hDL : L ≤ D := by dsimp only [D]; linarith only [hLa]
  have hDLa : L * a ≤ D := by dsimp only [D]; linarith only [hL]
  have hPoly : 1 + L * (t * Υ + a * t * Φ) ≤ D * (1 + t * Υ) * (1 + t * Φ) := calc
    _ = 1 + L * (t * Υ) + (L * a) * (t * Φ) := by ring
    _ ≤ D + D * (t * Υ) + D * (t * Φ) := add_le_add
      (add_le_add hD₁ (mul_le_mul_of_nonneg_right hDL hx))
      (mul_le_mul_of_nonneg_right hDLa hy)
    _ ≤ _ := by
      have hcross := mul_nonneg (zero_le_one.trans hD₁) (mul_nonneg hx hy)
      nlinarith only [hcross]
  have hG : Real.exp ((C₀ + 2) * T * Φ) * Real.exp (t * Φ) ≤
      Real.exp ((C₀ + 3 + 3 * L) * T * Φ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hLTF := mul_nonneg (mul_nonneg zero_le_three hL) hTF
    have hΦt := mul_le_mul_of_nonneg_right htT hΦ
    nlinarith only [hΦt, hLTF]
  have hU : 1 + 4 * T * Υ ≤ 4 * (1 + T * Υ) := by linarith
  have hE₁ : 1 ≤ Real.exp (t * Φ) := Real.one_le_exp hy
  have hE₂ : 1 + t * Φ ≤ Real.exp (t * Φ) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have hModelExp : Real.exp (3 * (L * Φ) * t) ≤
      Real.exp ((C₀ + 3 + 3 * L) * T * Φ) := by
    apply Real.exp_le_exp.mpr
    have hLt := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htT hΦ)
      (mul_nonneg zero_le_three hL)
    have hA := mul_nonneg (add_nonneg hC₀ zero_le_three) hTF
    nlinarith only [hLt, hA]
  have hP₀ : 1 ≤ 1 + T * Υ := le_add_of_nonneg_right hTU
  have hP₁ : 1 ≤ 1 + t * Υ := le_add_of_nonneg_right hx
  have hFF : 0 ≤ F := by dsimp only [F]; positivity
  have hHE : 0 ≤ Real.exp ((C₀ + 3 + 3 * L) * T * Φ) := Real.exp_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · calc
      F ≤ F * Real.exp (t * Φ) * (1 + t * Υ) :=
        (le_mul_of_one_le_right hFF hE₁).trans
          (le_mul_of_one_le_right (mul_nonneg hFF (Real.exp_nonneg _)) hP₁)
      _ = 4 * (Real.exp ((C₀ + 2) * T * Φ) * Real.exp (t * Φ)) *
          ((1 + 4 * T * Υ) / 4) * (1 + t * Υ) := by dsimp only [F]; ring
      _ ≤ 4 * H := by
        dsimp only [H]
        have hU' : (1 + 4 * T * Υ) / 4 ≤ 1 + T * Υ := (div_le_iff₀ four_pos).mpr
          (by linarith only [hU])
        calc
          _ ≤ 4 * Real.exp ((C₀ + 3 + 3 * L) * T * Φ) * (1 + T * Υ) * (1 + t * Υ) := by
            gcongr
          _ = _ := by ring
  · calc
      F * (1 + L * (t * Υ + a * t * Φ)) ≤ F * (D * (1 + t * Υ) * (1 + t * Φ)) :=
        mul_le_mul_of_nonneg_left hPoly hFF
      _ ≤ F * (D * (1 + t * Υ) * Real.exp (t * Φ)) := by gcongr
      _ = D * (Real.exp ((C₀ + 2) * T * Φ) * Real.exp (t * Φ)) *
          (1 + 4 * T * Υ) * (1 + t * Υ) := by dsimp only [F]; ring
      _ ≤ D * Real.exp ((C₀ + 3 + 3 * L) * T * Φ) *
          (4 * (1 + T * Υ)) * (1 + t * Υ) := by gcongr
      _ = 4 * D * H := by dsimp only [H]; ring
  · exact hModelExp.trans ((le_mul_of_one_le_right hHE hP₀).trans
      (le_mul_of_one_le_right (mul_nonneg hHE (zero_le_one.trans hP₀)) hP₁))

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem differentiableAt_localizedTimeZeroTraceColumnSkew
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E}
    (hq : IsCovHeatKernelCurv S act T B q) (ht : t ∈ Ioc 0 T)
    (y z : Fin 2 → ℝ) (hz : ∀ j, |z j| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ}
    (hψ : ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1)
    (e : OneFormVal E) :
    DifferentiableAt ℝ (localizedTimeZeroTraceColumnSkew S act hskew hB (q := q) t y ψ e) z := by
  let : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
  let D := oneFormDiagonalAction act
  let hSkew := oneFormDiagonalAction_inner_skew act hskew
  let P (w : Fin 2 → ℝ) := transportAlongRay D hSkew hB.1.continuousOn y t w 1
  let Q (w : Fin 2 → ℝ) := curvatureKernelTimeZeroTrace q t (torusProj y) (torusProj (y + w)) e
  have hLag : t ∈ Icc 0 (T - 0) := by simpa only [sub_zero] using Ioc_subset_Icc_self ht
  have hPs : DifferentiableAt ℝ P z := by
    have hSlice : DifferentiableAt ℝ (fun w : Fin 2 → ℝ => (t, w)) z :=
      (differentiableAt_const t).prodMk differentiableAt_id
    rw [← differentiableWithinAt_univ]
    exact (differentiableWithinAt_transportAlongRay_lagWalls D hSkew hB.1 y
      (ht.1.trans_le ht.2) (p := (t, z)) hLag (r := 1) ⟨zero_le_one, le_rfl⟩).comp z
      hSlice.differentiableWithinAt
      (fun w _ => ⟨hLag, mem_univ w⟩)
  let adj : (OneFormVal E →L[ℝ] OneFormVal E) →L[ℝ] OneFormVal E →L[ℝ] OneFormVal E :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj : DifferentiableAt ℝ (fun w => adj (P w)) z := adj.differentiableAt.comp z hPs
  have hQ : DifferentiableAt ℝ Q z := by
    exact (((contDiff_curvatureKernelTimeZeroTrace_of_skewAction S act hskew hB hq ht).comp
      (contDiff_const.prodMk (contDiff_const.add contDiff_id))).clm_apply
      (contDiff_const (c := e))).differentiable (by simp) z
  have hAdd : Continuous (fun w : Fin 2 → ℝ => y + w) := continuous_const.add continuous_id
  have hProj : Continuous (fun w : Fin 2 → ℝ => torusProj (y + w)) :=
    torusProj_isOpenQuotientMap.continuous.comp hAdd
  apply (hAdj.clm_apply hQ).congr_of_eventuallyEq
  filter_upwards [hAdd.continuousAt.tendsto.eventually (eventually_centredCellLift_torusProj hz),
    hProj.continuousAt.tendsto.eventually hψ] with w hCell hLocal
  have hCell' : centredCellLift y (torusProj (y + w)) - y = w := by
    rw [hCell, add_sub_cancel_left]
  have hψ' : ψ w = 1 := hCell' ▸ hLocal
  simp only [localizedTimeZeroTraceColumnSkew, adj, D, P, Q,
    localizedRayTransportOperator, hCell', hψ', one_smul]
  rfl


/-- On a fixed positive annulus, the actual cutoff commutator of the inverse-transported
time-zero column minus the stationary Mehler column has the tenth-power Gaussian gain.
The slab and lag gradient factors are kept explicit for the smallness estimate
in the Duhamel bound. See TeX lines 5955 and 5963–5967. -/
theorem eventually_exists_uniform_localizedTimeZeroTrace_cutoffCommutator_le_gaussian_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        t ∈ Ioc 0 T → T ≤ 1 →
        ∀ {Υ Φ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Ioo 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        ∀ (y z : Fin 2 → ℝ), (∀ j, |z j| < Real.pi) → ρ ≤ ‖z‖ →
        ∀ {ψ χ : (Fin 2 → ℝ) → ℝ},
        (∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) →
        (∀ j, |planePartial j χ z| ≤ M) → |planeLap χ z| ≤ M → |planeAngularV χ z| ≤ M →
        ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ →
        ∀ e : OneFormVal E,
          let F₀ := curvature S (B 0) (torusProj y) 0 1
          let X := act F₀
          let w (δ : Fin 2 → ℝ) :=
            localizedTimeZeroTraceColumnSkew S act hskew hB (q := q) t y ψ e δ -
              stationaryMehlerF X (hskew F₀) t δ e
          let L := ‖act.toContinuousBilinearMap‖
          ‖-(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j w z)
              - planeLap χ z • w z - planeAngularV χ z • diagBlock X (w z)‖ ≤
            C * Real.exp ((C₀ + 3 + 4 * L) * T * Φ) * (1 + T * Υ) * (1 + t * Υ) *
              t ^ (10 : ℕ) * t ^ (-1 : ℝ) * Real.exp (-(c * planeSq z / t)) * ‖e‖ := by
  have hColumns :=
    eventually_exists_uniform_localized_timeZeroTrace_column_and_partial_le_gaussian_of_skewAction
      S act hLie hskew
  filter_upwards [hColumns, eventually_ge_atTop (0 : ℝ)] with C₀ hColumn hC₀
  obtain ⟨c₀, Ccol, hc₀, hCcol, hColumn⟩ := hColumn
  let L := ‖act.toContinuousBilinearMap‖
  let a := 3 + 2 / c₀
  let D := 1 + L + L * a
  let α := min c₀ (1 / 4)
  have hα : 0 < α := lt_min hc₀ (by norm_num)
  obtain ⟨A, hA, hAbsorb⟩ := exists_rpow_mul_exp_le_pow_mul_exp_of_separated 9 hα hρ
  let c := α / 2 / 2
  let P₀ := 4 * Ccol + 1
  let P₁ := 4 * D * Ccol + 2
  let C := A * (4 * M * P₁ + M * P₀ + 1)
  have hL : 0 ≤ L := norm_nonneg act.toContinuousBilinearMap
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  have hP₁ : 0 ≤ P₁ := by dsimp only [P₁]; positivity
  refine ⟨c, C, div_pos (div_pos hα two_pos) two_pos, ?_, ?_⟩
  · dsimp only [C]
    positivity
  intro T t B hB q hq ht hT₁ Υ Φ hΥ hΦ hGrad hCurv y z hz hρz ψ χ hψ hχ₁ hχ₂ hχ₃
    hPole e F₀ X w L'
  have ht₁ : t ≤ 1 := ht.2.trans hT₁
  let K := L * Φ
  have hK : 0 ≤ K := mul_nonneg hL hΦ
  have hXK (u : E) : ‖X u‖ ≤ K * ‖u‖ := calc
    _ ≤ L * ‖F₀‖ * ‖u‖ := act.toContinuousBilinearMap.le_opNorm₂ F₀ u
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPole hL) (norm_nonneg _)
  let v := localizedTimeZeroTraceColumnSkew S act hskew hB (q := q) t y ψ e
  let f (δ : Fin 2 → ℝ) := stationaryMehlerF X (hskew F₀) t δ e
  have hdv : DifferentiableAt ℝ v z :=
    differentiableAt_localizedTimeZeroTraceColumnSkew S act hskew hB hq ht y z hz hψ e
  have hdf : DifferentiableAt ℝ f z :=
    ((contDiff_stationaryMehlerF_column (hskew F₀) t e).differentiable
      (by simp)) z
  have hCol := hColumn hB hq t ht ht₁ hΥ hΦ hGrad hCurv y z hz hψ e
  have hModel := stationaryMehler_cutoff_profile (hskew F₀) hK hXK
    ht.1 (show α ≤ 1 / 4 from min_le_right _ _) hz e
  let G₀ := Real.exp (-(c₀ * ‖z‖ ^ 2 / t))
  let G := Real.exp (-(α * ‖z‖ ^ 2 / t))
  let E := Real.exp (-(c * planeSq z / t))
  let F := Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)
  let H := Real.exp ((C₀ + 3 + 3 * L) * T * Φ) * (1 + T * Υ) * (1 + t * Υ)
  let Y₀ := t ^ (9 : ℕ) * E * ‖e‖
  let Y := A * H * Y₀
  have ht₀ : 0 ≤ t := ht.1.le
  have hT : 0 ≤ T := ht₀.trans ht.2
  have hG₀nn : 0 ≤ G₀ := Real.exp_nonneg _
  have hGnn : 0 ≤ G := Real.exp_nonneg _
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hY₀ : 0 ≤ Y₀ :=
    mul_nonneg (mul_nonneg (pow_nonneg ht₀ _) (Real.exp_nonneg _)) (norm_nonneg _)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hΘ := cutoff_curvature_prefactors_le hC₀ hL ht.1.le ht.2 hΦ hΥ ha
  have hFG : F ≤ 4 * H := hΘ.1
  have hFP : F * (1 + L * (t * Υ + a * t * Φ)) ≤ 4 * D * H := hΘ.2.1
  have hMP : Real.exp (3 * K * t) ≤ H := hΘ.2.2
  have hG₀ : G₀ ≤ G := Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left c₀ (1 / 4)) (sq_nonneg ‖z‖)) ht.1.le))
  have hE : Real.exp (-(α / 2 * ‖z‖ ^ 2 / t)) ≤ E :=
    exp_neg_norm_sq_le_planeSq (div_nonneg hα.le zero_le_two) ht.1 z
  have hAbs {p : ℝ} (hp : -2 ≤ p) : t ^ p * G * ‖e‖ ≤ A * Y₀ := calc
    _ ≤ (A * t ^ (9 : ℕ) * Real.exp (-(α / 2 * ‖z‖ ^ 2 / t))) * ‖e‖ :=
      mul_le_mul_of_nonneg_right (hAbsorb ht.1 ht₁ hρz hp) (norm_nonneg _)
    _ ≤ (A * t ^ (9 : ℕ) * E) * ‖e‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE (mul_nonneg hA.le (pow_nonneg ht.1.le _))) (norm_nonneg _)
    _ = _ := by dsimp only [Y₀]; ring
  have hLag : t ^ (-1 : ℝ) = t * t ^ (-2 : ℝ) := calc
    _ = t ^ ((1 : ℝ) + (-2)) := congrArg (fun p : ℝ => t ^ p) (by norm_num)
    _ = _ := by rw [Real.rpow_add ht.1, Real.rpow_one]
  have hAbs₀ : t ^ (-1 : ℝ) * G * ‖e‖ ≤ t * (A * Y₀) := calc
    _ = t * (t ^ (-2 : ℝ) * G * ‖e‖) := by rw [hLag]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hAbs le_rfl) ht.1.le
  have hAbsColumn₀ : t ^ (-1 : ℝ) * G₀ * ‖e‖ ≤ t * (A * Y₀) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₀
      (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)).trans hAbs₀
  have hAbsColumn₁ : t ^ (-(3 / 2) : ℝ) * G₀ * ‖e‖ ≤ A * Y₀ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG₀
      (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)).trans (hAbs (by norm_num))
  have hv₀ : ‖v z‖ ≤ 4 * Ccol * t * Y := calc
    _ ≤ Ccol * F * (t ^ (-1 : ℝ) * G₀) * ‖e‖ := by
      apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hCol.1
      exact mul_nonneg (mul_nonneg (mul_nonneg hCcol.le hF)
        (mul_nonneg (Real.rpow_nonneg ht₀ _) hG₀nn)) (norm_nonneg _)
    _ = Ccol * F * (t ^ (-1 : ℝ) * G₀ * ‖e‖) := by ring
    _ ≤ Ccol * (4 * H) * (t * (A * Y₀)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hFG hCcol.le) hAbsColumn₀
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht₀ _) hG₀nn) (norm_nonneg _))
        (by positivity)
    _ = _ := by dsimp only [Y]; ring
  have hv₁ (j : Fin 2) : ‖planePartialV j v z‖ ≤ 4 * D * Ccol * Y := by
    let p := 1 + L * (t * Υ + a * t * Φ)
    have hp : 0 ≤ p := by
      dsimp only [p]
      positivity
    calc
      _ ≤ Ccol * F * (t ^ (-(3 / 2) : ℝ) * (p * G₀)) * ‖e‖ := by
        apply (ENNReal.ofReal_le_ofReal_iff ?_).mp (hCol.2 j)
        exact mul_nonneg (mul_nonneg (mul_nonneg hCcol.le hF)
          (mul_nonneg (Real.rpow_nonneg ht.1.le _) (mul_nonneg hp (Real.exp_nonneg _))))
          (norm_nonneg _)
      _ = Ccol * (F * p) * (t ^ (-(3 / 2) : ℝ) * G₀ * ‖e‖) := by ring
      _ ≤ Ccol * (4 * D * H) * (A * Y₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hFP hCcol.le) hAbsColumn₁
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht₀ _) hG₀nn) (norm_nonneg _))
          (by positivity)
      _ = _ := by dsimp only [Y]; ring
  have hf₀ : ‖f z‖ ≤ t * Y := calc
    _ ≤ Real.exp (3 * K * t) * (t ^ (-1 : ℝ) * G * ‖e‖) := hModel.1
    _ ≤ H * (t * (A * Y₀)) := mul_le_mul hMP hAbs₀
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht₀ _) hGnn) (norm_nonneg _)) hH
    _ = _ := by dsimp only [Y]; ring
  have hf₁ (j : Fin 2) : ‖planePartialV j f z‖ ≤ 2 * Y := calc
    _ ≤ 2 * Real.exp (3 * K * t) * (t ^ (-2 : ℝ) * G * ‖e‖) := hModel.2 j
    _ ≤ (2 * H) * (A * Y₀) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hMP zero_le_two) (hAbs le_rfl)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht₀ _) hGnn) (norm_nonneg _))
        (mul_nonneg zero_le_two hH)
    _ = _ := by dsimp only [Y]; ring
  have hw₀ : ‖w z‖ ≤ (P₀ * t) * Y :=
    (norm_sub_le _ _).trans ((add_le_add hv₀ hf₀).trans_eq (by dsimp only [P₀]; ring))
  have hw₁ (j : Fin 2) : ‖planePartialV j w z‖ ≤ P₁ * Y := by
    change ‖planePartialV j (fun δ => v δ - f δ) z‖ ≤ _
    rw [planePartialV_sub_at hdv hdf]
    exact (norm_sub_le _ _).trans ((add_le_add (hv₁ j) (hf₁ j)).trans_eq
      (by dsimp only [P₁]; ring))
  have hR := norm_cutoffCommutator_le_of_profile hK hXK hM hχ₁ hχ₂ hχ₃
    (mul_nonneg hP₀ ht.1.le) hP₁ hY hw₀ hw₁
  let E₁ := Real.exp (L * T * Φ)
  have hE₁ : 1 ≤ E₁ := Real.one_le_exp (by positivity)
  have hAngle : (1 + K) * t ≤ E₁ := calc
    _ = t + L * Φ * t := by dsimp only [K]; ring
    _ ≤ 1 + L * T * Φ := add_le_add ht₁ (by
      rw [mul_right_comm L T Φ]
      exact mul_le_mul_of_nonneg_left ht.2 hK)
    _ ≤ _ := by rw [add_comm]; exact Real.add_one_le_exp _
  have hCoeff : 4 * M * P₁ + M * (1 + K) * (P₀ * t) ≤
      (4 * M * P₁ + M * P₀ + 1) * E₁ := calc
    _ = 4 * M * P₁ + (M * P₀) * ((1 + K) * t) := by ring
    _ ≤ (4 * M * P₁) * E₁ + (M * P₀) * E₁ :=
      add_le_add (le_mul_of_one_le_right (by positivity) hE₁)
        (mul_le_mul_of_nonneg_left hAngle (mul_nonneg hM hP₀))
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (zero_le_one.trans hE₁)
  have hTpow : t ^ (9 : ℕ) = t ^ (10 : ℕ) * t ^ (-1 : ℝ) := by
    symm
    rw [Real.rpow_neg_one]
    change (t ^ (9 : ℕ) * t) * t⁻¹ = t ^ (9 : ℕ)
    rw [mul_assoc, mul_inv_cancel₀ ht.1.ne', mul_one]
  refine hR.trans ((mul_le_mul_of_nonneg_right hCoeff hY).trans_eq ?_)
  dsimp only [C, Y, H, Y₀, L']
  rw [hTpow]
  have hEF : E₁ * Real.exp ((C₀ + 3 + 3 * L) * T * Φ) =
      Real.exp ((C₀ + 3 + 4 * L) * T * Φ) := by
    dsimp only [E₁]
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [← hEF]
  ring

end SkewAction

/-- On a fixed positive annulus, the actual cutoff commutator of the inverse-transported
time-zero column minus the stationary Mehler column has the tenth-power Gaussian gain.
The slab and lag gradient factors are kept explicit for the smallness estimate
in the Duhamel bound. See TeX lines 5955 and 5963–5967. -/
theorem eventually_exists_uniform_localizedTimeZeroTrace_cutoffCommutator_le_gaussian
    (S : YMHSetting n 𝔤 V) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        t ∈ Ioc 0 T → T ≤ 1 →
        ∀ {Υ Φ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ) →
        (∀ r ∈ Ioo 0 T, ∀ x, ‖curvature S (B r) x 0 1‖ ≤ Φ) →
        ∀ (y z : Fin 2 → ℝ), (∀ j, |z j| < Real.pi) → ρ ≤ ‖z‖ →
        ∀ {ψ χ : (Fin 2 → ℝ) → ℝ},
        (∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) →
        (∀ j, |planePartial j χ z| ≤ M) → |planeLap χ z| ≤ M → |planeAngularV χ z| ≤ M →
        ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ →
        ∀ e : OneFormVal 𝔤,
          let F₀ := curvature S (B 0) (torusProj y) 0 1
          let X := S.bracket F₀
          let w (δ : Fin 2 → ℝ) :=
            localizedTimeZeroTraceColumn S hB (q := q) t y ψ e δ -
              stationaryMehlerF X (S.inner_bracket_left F₀) t δ e
          let L := ‖S.bracket.toContinuousBilinearMap‖
          ‖-(∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j w z)
              - planeLap χ z • w z - planeAngularV χ z • diagBlock X (w z)‖ ≤
            C * Real.exp ((C₀ + 3 + 4 * L) * T * Φ) * (1 + T * Υ) * (1 + t * Υ) *
              t ^ (10 : ℕ) * t ^ (-1 : ℝ) * Real.exp (-(c * planeSq z / t)) * ‖e‖ := by
  simpa only [localizedTimeZeroTraceColumnSkew, localizedTimeZeroTraceColumn] using
    eventually_exists_uniform_localizedTimeZeroTrace_cutoffCommutator_le_gaussian_of_skewAction
      S S.bracket S.inner_bracket_left S.bracket_act hρ hM

end YangMillsGlobal.Proofs

end
