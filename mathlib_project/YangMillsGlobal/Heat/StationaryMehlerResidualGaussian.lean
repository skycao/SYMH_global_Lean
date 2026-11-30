/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerInitialGaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import YangMillsGlobal.Heat.CurvatureKernelBounds
import YangMillsGlobal.Heat.OperatorColumnLaplacian
import YangMillsGlobal.Heat.StationaryMehlerActualAnnulus
import YangMillsGlobal.Heat.StationaryMehlerAngularCancellation
import YangMillsGlobal.Heat.StationaryMehlerCurvatureJetBounds
import YangMillsGlobal.Heat.StationaryMehlerCurvatureRotation
import YangMillsGlobal.Heat.StationaryMehlerDuhamelPairing
import YangMillsGlobal.Heat.StationaryMehlerGaussianWeights
import YangMillsGlobal.Heat.StationaryMehlerGreenIdentity
import YangMillsGlobal.Heat.StationaryMehlerIntegrationByParts
import YangMillsGlobal.Heat.StationaryMehlerLocalized
import YangMillsGlobal.Heat.StationaryMehlerRemainderDuhamelBounds
import YangMillsGlobal.Heat.StationaryMehlerSecondOrder
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Gaussian control of the localized Mehler forcing

The short-time Gaussian profiles of the actual and model columns control the
integrability of their residual in the Duhamel formula, TeX L5946–5975. -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

/-- The cutoff and its first, Laplacian, and angular derivatives are bounded
on its compact support. -/
theorem exists_uniform_norm_cutoff_partials_and_lap
    {χ : (Fin 2 → ℝ) → ℝ} (hχ : ContDiff ℝ 2 χ) (hK : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ tsupport χ,
      ‖χ z‖ ≤ M ∧ (∀ j, ‖planePartial j χ z‖ ≤ M) ∧
        ‖planeLap χ z‖ ≤ M ∧ ‖planeAngularV χ z‖ ≤ M := by
  have h₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hP (j : Fin 2) : Continuous (planePartial j χ) := continuous_planePartialV h₁ j
  have hLap : Continuous (planeLap χ) := by
    unfold planeLap
    exact continuous_finsetSum _ fun j _ =>
      continuous_planePartialV (contDiff_planePartialV hχ j) j
  have hAng : Continuous (planeAngularV χ) := continuous_planeAngularV h₁
  let f (z : Fin 2 → ℝ) :=
    ‖χ z‖ + (‖planePartial 0 χ z‖ + ‖planePartial 1 χ z‖) +
      ‖planeLap χ z‖ + ‖planeAngularV χ z‖
  have hf : Continuous f :=
    ((hχ.continuous.norm.add ((hP 0).norm.add (hP 1).norm)).add hLap.norm).add hAng.norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  have h := (hM z hz).trans (le_max_left M 0)
  rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)] at h
  dsimp only [f] at h
  have hχ₀ := norm_nonneg (χ z)
  have hP₀ := norm_nonneg (planePartial 0 χ z)
  have hP₁ := norm_nonneg (planePartial 1 χ z)
  have hL₀ := norm_nonneg (planeLap χ z)
  have hA₀ := norm_nonneg (planeAngularV χ z)
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  have h0 : ‖planePartial 0 χ z‖ ≤ max M 0 := by linarith
  have h1 : ‖planePartial 1 χ z‖ ≤ max M 0 := by linarith
  intro j
  fin_cases j
  · exact h0
  · exact h1

private theorem planeSq_le_twice_sq_norm (x : Fin 2 → ℝ) : planeSq x ≤ 2 * ‖x‖ ^ 2 := by
  have h (j : Fin 2) : x j ^ 2 ≤ ‖x‖ ^ 2 := by
    have h' := pow_le_pow_left₀ (norm_nonneg (x j)) (norm_le_pi_norm x j) 2
    simpa only [Real.norm_eq_abs, sq_abs] using h'
  unfold planeSq
  linarith only [h 0, h 1]

private theorem planeCutoffDerivatives_eq_zero_of_eventually_const
    {χ : (Fin 2 → ℝ) → ℝ} {z : Fin 2 → ℝ} {a : ℝ} (hχ : ContDiff ℝ 2 χ)
    (h : χ =ᶠ[𝓝 z] fun _ => a) :
    (∀ j, planePartial j χ z = 0) ∧ planeLap χ z = 0 ∧ planeAngularV χ z = 0 := by
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hP (j : Fin 2) : planePartialV j χ =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h.eventuallyEq_nhds] with w hw
    rw [planePartialV_eq_fderiv (hd w), hw.fderiv_eq]
    simp
  refine ⟨fun j => (hP j).self_of_nhds, ?_, ?_⟩
  · unfold planeLap
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : Differentiable ℝ (planePartialV j χ) :=
      (contDiff_planePartialV hχ j).differentiable (by simp)
    change planePartialV j (planePartialV j χ) z = 0
    rw [planePartialV_eq_fderiv (hj z), (hP j).fderiv_eq]
    simp
  · rw [planeAngularV_eq_partials (hd z), (hP 0).self_of_nhds, (hP 1).self_of_nhds]
    simp

private theorem exp_neg_norm_sq_le_planeSq {a c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t)
    (ha : 2 * c ≤ a) (z : Fin 2 → ℝ) :
    Real.exp (-(a * ‖z‖ ^ 2 / t)) ≤ Real.exp (-(c * planeSq z / t)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine div_le_div_of_nonneg_right ?_ ht.le
  calc
    c * planeSq z ≤ c * (2 * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (planeSq_le_twice_sq_norm z) hc
    _ = (2 * c) * ‖z‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha (sq_nonneg _)

private theorem weighted_mehlerColumn_le_gaussian {t c β ℓ C E v w₀ w₁ : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c) (hβ : 4 * c ≤ β)
    (z : Fin 2 → ℝ) (hℓ₀ : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * ‖z‖)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hv : v ≤ C * (t ^ (-1 : ℝ) * Real.exp (-(β * ‖z‖ ^ 2 / t))) * E)
    (hw₀ : w₀ ≤ C * ((t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) *
      Real.exp (-(β * ‖z‖ ^ 2 / t))) * E)
    (hw₁ : w₁ ≤ C * ((t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) *
      Real.exp (-(β * ‖z‖ ^ 2 / t))) * E) :
    (t + ℓ) * v + (t + ℓ ^ 2) * (w₀ + w₁) ≤
      C * ((3 + 2 / (2 * c)) + 4 * (1 + 4 / (2 * c))) *
        (t ^ (-(1 / 2) : ℝ) * Real.exp (-(c * planeSq z / t)) * E) := by
  let G := Real.exp (-(c * planeSq z / t))
  let B := 3 + 2 / (2 * c)
  let D := 1 + 4 / (2 * c)
  let L₀ := t ^ (-1 : ℝ)
  let L₁ := t ^ (-(3 / 2) : ℝ)
  let L := t ^ (-(1 / 2) : ℝ)
  let H := Real.exp (-(β * ‖z‖ ^ 2 / t))
  have hL₀ : 0 ≤ L₀ := Real.rpow_nonneg ht.le _
  have hL₁ : 0 ≤ L₁ := Real.rpow_nonneg ht.le _
  have hH : H ≤ Real.exp (-(2 * (2 * c) * ‖z‖ ^ 2 / t)) := by
    apply Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ ht.le))
    exact mul_le_mul_of_nonneg_right (by linarith only [hβ]) (sq_nonneg _)
  have hG : Real.exp (-(2 * c * ‖z‖ ^ 2 / t)) ≤ G :=
    exp_neg_norm_sq_le_planeSq hc.le ht le_rfl z
  have h2c : 0 < 2 * c := mul_pos two_pos hc
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hℓt : 0 ≤ t + ℓ := add_nonneg ht.le hℓ₀
  have hℓsq : 0 ≤ t + ℓ ^ 2 := add_nonneg ht.le (sq_nonneg _)
  have hLinear : (t + ℓ) * H ≤ B * √t * G := calc
    _ ≤ (t + ℓ) * Real.exp (-(2 * (2 * c) * ‖z‖ ^ 2 / t)) :=
      mul_le_mul_of_nonneg_left hH hℓt
    _ ≤ B * √t * Real.exp (-(2 * c * ‖z‖ ^ 2 / t)) :=
      add_displacement_mul_gaussian_le ht ht₁ h2c (norm_nonneg z) hℓ
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (mul_nonneg hB (Real.sqrt_nonneg _))
  have hQuadratic : (t + ℓ ^ 2) * H ≤ D * t * G := calc
    _ ≤ (t + ℓ ^ 2) * Real.exp (-(2 * (2 * c) * ‖z‖ ^ 2 / t)) :=
      mul_le_mul_of_nonneg_left hH hℓsq
    _ ≤ D * t * Real.exp (-(2 * c * ‖z‖ ^ 2 / t)) :=
      add_displacement_sq_mul_gaussian_le ht h2c (norm_nonneg z) hℓ₀ hℓ
    _ ≤ _ := mul_le_mul_of_nonneg_left hG (mul_nonneg hD ht.le)
  have hValuePower : L₀ * √t = L := by
    dsimp only [L₀, L]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    norm_num
  have hL₀t : t * L₀ = 1 := by
    dsimp only [L₀]
    rw [Real.rpow_neg_one, mul_inv_cancel₀ ht.ne']
  have hL₁t : t * L₁ = L := by
    calc
      _ = t ^ (1 : ℝ) * t ^ (-(3 / 2) : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht]; norm_num [L]
  have hOne : 1 ≤ L := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : -(1 / 2 : ℝ) ≤ 0))
  have hDerivativePower : t * (L₀ + L₁) ≤ 2 * L := by
    rw [mul_add, hL₀t, hL₁t]
    linarith only [hOne]
  have hValue : (t + ℓ) * v ≤ C * B * (L * G * E) := calc
    _ ≤ (t + ℓ) * (C * (L₀ * H) * E) := mul_le_mul_of_nonneg_left hv hℓt
    _ = (C * L₀ * E) * ((t + ℓ) * H) := by ring
    _ ≤ (C * L₀ * E) * (B * √t * G) :=
      mul_le_mul_of_nonneg_left hLinear (mul_nonneg (mul_nonneg hC hL₀) hE)
    _ = C * B * ((L₀ * √t) * G * E) := by ring
    _ = _ := by rw [hValuePower]
  have hDerivative : (t + ℓ ^ 2) * (w₀ + w₁) ≤ C * (4 * D) * (L * G * E) := calc
    _ ≤ (t + ℓ ^ 2) * (C * ((L₀ + L₁) * H) * E + C * ((L₀ + L₁) * H) * E) :=
      mul_le_mul_of_nonneg_left (add_le_add hw₀ hw₁) hℓsq
    _ = (2 * C * (L₀ + L₁) * E) * ((t + ℓ ^ 2) * H) := by ring
    _ ≤ (2 * C * (L₀ + L₁) * E) * (D * t * G) :=
      mul_le_mul_of_nonneg_left hQuadratic
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) (add_nonneg hL₀ hL₁)) hE)
    _ = (2 * C * D * G * E) * (t * (L₀ + L₁)) := by ring
    _ ≤ (2 * C * D * G * E) * (2 * L) :=
      mul_le_mul_of_nonneg_left hDerivativePower (by dsimp only [G]; positivity)
    _ = _ := by ring
  exact (add_le_add hValue hDerivative).trans_eq (by dsimp only [B, D, L, G]; ring)

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem exists_norm_mehlerInteriorForcing_le
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (y : Fin 2 → ℝ)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, t ≤ 1 →
      ∀ z : Fin 2 → ℝ, ‖z‖ ≤ 1 → (∀ j, |z j| < Real.pi) → (∀ᶠ w in 𝓝 z, ψ w = 1) →
        ∀ (Q : OneFormVal 𝔤) (w : Fin 2 → OneFormVal 𝔤),
      let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
      let D := oneFormDiagonalAction S.bracket
      let P := fun r => localizedRayTransportOperator D
        (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y r
      let θ := torusProj (y + z)
      let v := (P t θ).adjoint Q
      let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
      ‖-(P t θ).adjoint
          ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v) +
        (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
          (covD (leftOperatorAct D) (B t) j (P t) θ (w j))) +
        (P t θ).adjoint (Proofs.curvatureHeatPotential S S.bracket (B t) θ Q) -
        ((2 : ℝ) • rotBlock X v + (planeSq z / 4) • diagBlock (X ∘ₗ X) v +
          diagBlock X ((-z 1) • w 0 + z 0 • w 1))‖ ≤
        C * ((t + ∑ j : Fin 2, |z j|) * ‖v‖ +
          (t + (∑ j : Fin 2, |z j|) ^ 2) * (‖w 0‖ + ‖w 1‖)) := by
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  let F₀ := curvature S (B 0) (torusProj y) 0 1
  let X := S.bracket F₀
  let D := oneFormDiagonalAction S.bracket
  let hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
  have hBracket (a b : 𝔤) :
      D.toContinuousBilinearMap (S.bracket.toContinuousBilinearMap a b) =
        (D.toContinuousBilinearMap a).comp (D.toContinuousBilinearMap b) -
          (D.toContinuousBilinearMap b).comp (D.toContinuousBilinearMap a) := by
    apply ContinuousLinearMap.ext
    intro e
    apply PiLp.ext
    intro j
    exact S.bracket_act a b (e j)
  obtain ⟨a, _, ha, _, hTime, _⟩ :=
    exists_uniform_timeDerivative_and_curvature_bounds S hT hB
  obtain ⟨b, bₓ, hb, hbₓ, hCurvTime, hCurvSpace⟩ :=
    exists_uniform_curvature01_timeDerivative_and_covD_bounds S hT hB
  let R := ‖D.toContinuousBilinearMap‖
  let J := R * (a + 2 * b + 2 * bₓ)
  let M := 2 * ‖D.toContinuousBilinearMap F₀‖
  let C₁ := R * a / 2 + 2 * J * (M + 3 * J) +
    (4 * J * (3 * J + M / 2) + 4 * M * J + R * a) / 3
  let C₂ := R * (a + 2 * (2 * b + bₓ) / 3)
  let C₃ := 2 * ‖S.bracket.toContinuousBilinearMap‖ * (b + bₓ)
  have hR : 0 ≤ R := norm_nonneg _
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro t ht ht₁ z hz₁ hzCell hψlocal Q w _ D' P θ v X'
  have ht' : t ∈ Ioo 0 (T - 0) := by simpa only [sub_zero] using ht
  let ℓ := ∑ j : Fin 2, |z j|
  have hℓ₀ : 0 ≤ ℓ := Finset.sum_nonneg fun i _ => abs_nonneg (z i)
  have hℓ₂ : ℓ ≤ 2 := by
    have hCoord (j : Fin 2) : |z j| ≤ 1 :=
      (show |z j| ≤ ‖z‖ from by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j).trans hz₁
    rw [show ℓ = |z 0| + |z 1| from Fin.sum_univ_two _]
    linarith only [hCoord 0, hCoord 1]
  have htℓ : t * ℓ ≤ 2 * t := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hℓ₂ ht.1.le
  have hℓsq : ℓ ^ 2 ≤ 2 * ℓ := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hℓ₂ hℓ₀
  have hSum₀ : 0 ≤ t + ℓ := add_nonneg ht.1.le hℓ₀
  have hSum₃ : t + ℓ ≤ 3 := by linarith only [ht₁, hℓ₂]
  let Z := t * ℓ * b + ℓ ^ 2 * bₓ
  let A := R * (t * a + Z)
  let B₀ := R * (t * a / 2 + Z / 3)
  let m := ℓ * ‖D.toContinuousBilinearMap F₀‖
  have hZ : Z ≤ 2 * t * b + 2 * ℓ * bₓ :=
    add_le_add (mul_le_mul_of_nonneg_right htℓ hb) (mul_le_mul_of_nonneg_right hℓsq hbₓ)
  have hZ₀ : 0 ≤ Z := add_nonneg (mul_nonneg (mul_nonneg ht.1.le hℓ₀) hb)
    (mul_nonneg (sq_nonneg ℓ) hbₓ)
  have hA : A ≤ J * (t + ℓ) := by
    have h : t * a + Z ≤ (a + 2 * b + 2 * bₓ) * (t + ℓ) := by
      nlinarith only [hZ, mul_nonneg hℓ₀ ha, mul_nonneg hℓ₀ hb, mul_nonneg ht.1.le hbₓ]
    exact (mul_le_mul_of_nonneg_left h hR).trans_eq (by dsimp only [J]; ring)
  have hB₀ : B₀ ≤ A := by
    dsimp only [A, B₀]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (div_le_self (mul_nonneg ht.1.le ha) (by norm_num))
      (div_le_self hZ₀ (by norm_num))) hR
  have hB₀J : B₀ ≤ J * (t + ℓ) := hB₀.trans hA
  have hB₀₃ : B₀ ≤ 3 * J := by
    calc
      _ ≤ J * (t + ℓ) := hB₀J
      _ ≤ J * 3 := mul_le_mul_of_nonneg_left hSum₃ hJ
      _ = _ := mul_comm _ _
  have hm : m ≤ M := mul_le_mul_of_nonneg_right hℓ₂ (norm_nonneg _)
  have hA₀ : 0 ≤ A := mul_nonneg hR (add_nonneg (mul_nonneg ht.1.le ha) hZ₀)
  have hB₀₀ : 0 ≤ B₀ := mul_nonneg hR (add_nonneg
    (div_nonneg (mul_nonneg ht.1.le ha) (by norm_num)) (div_nonneg hZ₀ (by norm_num)))
  have hm₀ : 0 ≤ m := mul_nonneg hℓ₀ (norm_nonneg _)
  have hBt (r : ℝ) (hr : r ∈ Ioc 0 t) (x : Torus2) (j : Fin 2) :
      ‖deriv (fun s => B s x) r j‖ ≤ a := hTime r ⟨hr.1, hr.2.trans_lt ht.2⟩ x j
  have hFt (r : ℝ) (hr : r ∈ Ioc 0 t) (x : Torus2) :
      ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ b :=
    hCurvTime r ⟨hr.1, hr.2.trans_lt ht.2⟩ x
  have hFx (r : ℝ) (hr : r ∈ Ioc 0 t) (x : Torus2) (j : Fin 2) :
      ‖covD S.bracket (B r) j (fun w => curvature S (B r) w 0 1) x‖ ≤ bₓ :=
    hCurvSpace r ⟨hr.1.le, hr.2.trans ht.2.le⟩ x j
  let g₁ := -(P t θ).adjoint
    ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v)
  let g₂ := (2 : ℝ) • ∑ j : Fin 2, (P t θ).adjoint
    (covD (leftOperatorAct D) (B t) j (P t) θ (w j))
  let g₃ := (P t θ).adjoint (Proofs.curvatureHeatPotential S S.bracket (B t) θ Q)
  let S₁ := (planeSq z / 4) • diagBlock (X ∘ₗ X) v
  let S₂ := diagBlock X ((-z 1) • w 0 + z 0 • w 1)
  let S₃ := (2 : ℝ) • rotBlock X v
  let g₄ := S₃ + S₁ + S₂
  have h₁G : ‖g₁ - S₁‖ ≤ C₁ * (t + ℓ) * ‖v‖ := by
    have hModel : D.toContinuousBilinearMap F₀ (D.toContinuousBilinearMap F₀ v) =
        diagBlock (X ∘ₗ X) v := by
      apply PiLp.ext
      intro i
      rfl
    have h := norm_adjoint_apply_timeDerivative_sub_covLap_add_stationarySquare_le
      S D hSkew hBracket hB y ht' v hψ hρ hψρ hzCell hψlocal
      (by simpa only [zero_add] using hBt) (by simpa only [zero_add] using hFt)
      (by simpa only [zero_add] using hFx)
    simp only [zero_add] at h
    change ‖(P t θ).adjoint
        ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v) +
        (planeSq z / 4) • D.toContinuousBilinearMap F₀ (D.toContinuousBilinearMap F₀ v)‖ ≤
      (R * ℓ * a / 2 + 2 * B₀ * (m + B₀) +
        (4 * A * (B₀ + m / 2) + 4 * m * B₀ + R * ℓ * a) / 3) * ‖v‖ at h
    rw [hModel] at h
    have hCap : R * ℓ * a / 2 + 2 * B₀ * (m + B₀) +
        (4 * A * (B₀ + m / 2) + 4 * m * B₀ + R * ℓ * a) / 3 ≤ C₁ * (t + ℓ) := by
      have hCoord : ℓ ≤ t + ℓ := le_add_of_nonneg_left ht.1.le
      calc
        _ ≤ R * (t + ℓ) * a / 2 + 2 * (J * (t + ℓ)) * (M + 3 * J) +
            (4 * (J * (t + ℓ)) * (3 * J + M / 2) + 4 * M * (J * (t + ℓ)) +
              R * (t + ℓ) * a) / 3 := by gcongr
        _ = _ := by dsimp only [C₁]; ring
    dsimp only [g₁, S₁]
    rw [sub_eq_add_neg, ← neg_add, norm_neg]
    exact h.trans (mul_le_mul_of_nonneg_right hCap (norm_nonneg _))
  have h₂G : ‖g₂ - S₂‖ ≤ C₂ * (t + ℓ ^ 2) * (‖w 0‖ + ‖w 1‖) := by
    have h := norm_localizedMehler_firstOrder_sub_angular_le S hB ht y z hzCell
      hψ hρ hψρ hψlocal hBt hFt hFx w
    change ‖g₂ - diagBlock X ((-z 1) • w 0 + z 0 • w 1)‖ ≤
      R * (t * a + 2 * Z / 3) * (‖w 0‖ + ‖w 1‖) at h
    have hCap : R * (t * a + 2 * Z / 3) ≤ C₂ * (t + ℓ ^ 2) := by
      have hZ' : Z ≤ t * (2 * b) + ℓ ^ 2 * bₓ := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ₂ ht.1.le) hb
        dsimp only [Z]
        linarith only [h]
      have hPoly : t * a + 2 * Z / 3 ≤ (a + 2 * (2 * b + bₓ) / 3) * (t + ℓ ^ 2) := by
        nlinarith only [hZ', mul_nonneg (sq_nonneg ℓ) ha,
          mul_nonneg (sq_nonneg ℓ) hb, mul_nonneg ht.1.le hbₓ]
      exact (mul_le_mul_of_nonneg_left hPoly hR).trans_eq (by dsimp only [C₂]; ring)
    exact h.trans (mul_le_mul_of_nonneg_right hCap (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have h₃G : ‖g₃ - S₃‖ ≤ C₃ * (t + ℓ) * ‖v‖ := by
    have h := norm_localizedMehler_curvature_sub_rotation_le S hB ht y z hzCell
      hψlocal.self_of_nhds hFt hFx Q
    have hCap : 2 * ‖S.bracket.toContinuousBilinearMap‖ * (t * b + ℓ * bₓ) ≤
        C₃ * (t + ℓ) := by
      have h : t * b + ℓ * bₓ ≤ (b + bₓ) * (t + ℓ) := by
        nlinarith only [mul_nonneg hℓ₀ hb, mul_nonneg ht.1.le hbₓ]
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [C₃]; ring)
    dsimp only [g₃, S₃]
    rw [Proofs.curvatureHeatPotential_apply, map_smul]
    exact h.trans (mul_le_mul_of_nonneg_right hCap (norm_nonneg _))
  let G₀ := g₁ + g₂ + g₃ - g₄
  have hSum : G₀ = (g₁ - S₁) + (g₂ - S₂) + (g₃ - S₃) := by
    dsimp only [G₀, g₄]
    abel
  change ‖G₀‖ ≤ _
  rw [hSum]
  have h₁ : C₁ + C₃ ≤ C₁ + C₂ + C₃ := by linarith only [hC₂]
  have h₂ : C₂ ≤ C₁ + C₂ + C₃ := by linarith only [hC₁, hC₃]
  have hWeight : 0 ≤ (t + ℓ ^ 2) * (‖w 0‖ + ‖w 1‖) :=
    mul_nonneg (add_nonneg ht.1.le (sq_nonneg ℓ)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ C₁ * (t + ℓ) * ‖v‖ + C₂ * (t + ℓ ^ 2) * (‖w 0‖ + ‖w 1‖) +
          C₃ * (t + ℓ) * ‖v‖ :=
      (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add h₁G h₂G)) h₃G)
    _ = (C₁ + C₃) * ((t + ℓ) * ‖v‖) + C₂ * ((t + ℓ ^ 2) * (‖w 0‖ + ‖w 1‖)) := by ring
    _ ≤ (C₁ + C₂ + C₃) * ((t + ℓ) * ‖v‖) +
          (C₁ + C₂ + C₃) * ((t + ℓ ^ 2) * (‖w 0‖ + ‖w 1‖)) :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hSum₀ (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right h₂ hWeight)
    _ = _ := by ring

private theorem exists_norm_localizedMehlerTimeZeroResidual_le_gaussian_with_cutoff_radius
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hχflat : ∀ z, ‖z‖ < δ → χ =ᶠ[𝓝 z] fun _ => 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ t ∈ Ioo 0 T, t ≤ 1 → ∀ z : Fin 2 → ℝ, ∀ e : OneFormVal 𝔤,
        let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
        let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
        let g := deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z
        ‖g‖ ≤ C * (((t ^ (-(1 / 2) : ℝ) + (t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) *
          Real.exp (-(c * δ ^ 2 / t))) * Real.exp (-(c * planeSq z / t))) * ‖e‖) := by
  let : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
  let F₀ := curvature S (B 0) (torusProj y) 0 1
  let X := S.bracket F₀
  let hX := S.inner_bracket_left F₀
  let D := oneFormDiagonalAction S.bracket
  let hSkew := oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left
  obtain ⟨r, Cᵥ, hr, hCᵥ, hColumn⟩ :=
    exists_norm_localizedRayTransport_timeZeroTrace_column_and_partial_le_gaussian S hT hB hq ψ
  obtain ⟨Cₛ, hCₛ, hModel⟩ := exists_norm_stationaryMehlerF_column_and_partial_le_gaussian hX
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) (1 / 10)).of_isClosed_subset (isClosed_tsupport χ) hχs
  obtain ⟨Cχ, hCχ, hCutoff⟩ := exists_uniform_norm_cutoff_partials_and_lap hχ hχc
  obtain ⟨C, hC, hInterior⟩ := exists_norm_mehlerInteriorForcing_le S hT hB y hψ hρ hψρ
  let CD := ‖diagBlockCLM X‖
  have hCD : 0 ≤ CD := norm_nonneg _
  let K := Cᵥ + Cₛ + Cχ + C + CD
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCvK : Cᵥ ≤ K := by dsimp only [K]; linarith
  have hCsK : Cₛ ≤ K := by dsimp only [K]; linarith
  have hCχK : Cχ ≤ K := by dsimp only [K]; linarith
  have hCK : C ≤ K := by dsimp only [K]; linarith
  have hCDK : CD ≤ K := by dsimp only [K]; linarith
  let c := min r (1 / 8) / 4
  have hc : 0 < c := div_pos (lt_min hr (by norm_num)) (by norm_num)
  have hcr : 4 * c ≤ r := by dsimp only [c]; linarith only [min_le_left r (1 / 8)]
  have hc₈ : 4 * c ≤ 1 / 8 := by dsimp only [c]; linarith only [min_le_right r (1 / 8)]
  let K₀ := K * C * Cᵥ * ((3 + 2 / (2 * c)) + 4 * (1 + 4 / (2 * c)))
  let K₁ := 10 * K ^ 2 + 2 * K ^ 3
  have hK₀ : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  refine ⟨c, max K₀ K₁, hc, (by linarith), (hK₀.trans (le_max_left _ _)), ?_⟩
  intro t ht ht₁ z e u X' g
  let L₀ := t ^ (-1 : ℝ)
  let L₁ := t ^ (-(3 / 2) : ℝ)
  let L := t ^ (-(1 / 2) : ℝ)
  let G := Real.exp (-(c * planeSq z / t))
  let E := Real.exp (-(c * δ ^ 2 / t))
  let W₀ := L * G * ‖e‖
  let W := ((L₀ + L₁) * E) * G * ‖e‖
  have h₀ : 0 ≤ L₀ := Real.rpow_nonneg ht.1.le _
  have h₁ : 0 ≤ L₁ := Real.rpow_nonneg ht.1.le _
  have hW₀ : 0 ≤ W₀ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_nonneg _)) (norm_nonneg _)
  have hW : 0 ≤ W := by dsimp only [W, E, G]; positivity
  by_cases hz : z ∈ tsupport χ
  swap
  · obtain ⟨_, hZero⟩ :=
      continuousOn_and_eq_zero_localizedMehlerTimeZeroResidual S hB hq y e hψ hρ hψρ hχ
    have hg₀ : g = 0 := hZero t ht z hz
    rw [hg₀, norm_zero]
    change 0 ≤ max K₀ K₁ * ((L + (L₀ + L₁) * E) * G * ‖e‖)
    have hRhs : (L + (L₀ + L₁) * E) * G * ‖e‖ = W₀ + W := by
      dsimp only [W₀, W]; ring
    rw [hRhs]
    exact mul_nonneg (hK₀.trans (le_max_left _ _)) (add_nonneg hW₀ hW)
  have hz₁ : ‖z‖ ≤ 1 := by
    have hz' : ‖z‖ ≤ (1 / 10 : ℝ) := by simpa [Metric.mem_closedBall] using hχs hz
    linarith
  have hzCell (j : Fin 2) : |z j| < Real.pi := by
    have h : |z j| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
    linarith [Real.pi_gt_three]
  have hLift : ∀ᶠ w in 𝓝 z, centredCellLift y (torusProj (y + w)) = y + w :=
    (continuous_const.add continuous_id).continuousAt.tendsto.eventually
      (eventually_centredCellLift_torusProj hzCell)
  have hProj : Continuous (fun w : Fin 2 → ℝ => torusProj (y + w)) :=
    torusProj_isOpenQuotientMap.continuous.comp (continuous_const.add continuous_id)
  have hψlocal : ∀ᶠ w in 𝓝 z, ψ w = 1 := by
    filter_upwards [hLift, hProj.continuousAt.tendsto.eventually (hplateau z hz)] with w hₗ hψw
    simpa only [hₗ, add_sub_cancel_left] using hψw
  let P := fun r => localizedRayTransportOperator D hSkew hB.1.continuousOn ψ y r
  let Q (x : Torus2) := Proofs.curvatureKernelTimeZeroTrace q t (torusProj y) x e
  let θ := torusProj (y + z)
  let v (w : Fin 2 → ℝ) := (P t (torusProj (y + w))).adjoint (Q (torusProj (y + w)))
  let f (w : Fin 2 → ℝ) := stationaryMehlerF X hX t w e
  let d (w : Fin 2 → ℝ) := v w - f w
  have ht' : t ∈ Ioo 0 (T - 0) := by simpa only [sub_zero] using ht
  obtain ⟨hv₀, hv₁⟩ := hColumn t ht ht₁ y z hzCell (hplateau z hz) e
  obtain ⟨hf₀, hf₁⟩ := hModel t ht.1 ht₁ z e
  have hRate : Real.exp (-(‖z‖ ^ 2 / (8 * t))) = Real.exp (-((1 / 8) * ‖z‖ ^ 2 / t)) := by
    congr 1
    field_simp [ht.1.ne']
  rw [hRate] at hf₀ hf₁
  have hPspace : ContDiff ℝ 2 (P t ∘ torusProj) :=
    ((contDiffOn_localizedRayTransportOperator D hSkew hB.1 y hψ hρ hψρ).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht', mem_univ _⟩)).of_le (by simp)
  let adj : (OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) →L[ℝ] OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hPs : ContDiff ℝ 2 (fun w : Fin 2 → ℝ => adj (P t (torusProj (y + w)))) :=
    adj.contDiff.comp (hPspace.comp (contDiff_const.add contDiff_id))
  have hQs : ContDiff ℝ 2 (fun w : Fin 2 → ℝ => Q (torusProj (y + w))) :=
    ((ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) e).contDiff.comp
      ((Proofs.contDiff_curvatureKernelTimeZeroTrace S hB hq (Ioo_subset_Ioc_self ht)).comp
        (contDiff_const.prodMk (contDiff_const.add contDiff_id)))).of_le (by simp)
  have hdv : Differentiable ℝ v := (hPs.clm_apply hQs).differentiable (by norm_num)
  have hdf : Differentiable ℝ f :=
    ((contDiffOn_stationaryMehlerF_column_positive hX e).comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht.1, mem_univ _⟩)).differentiable (by simp)
  let g₁ := -(P t θ).adjoint
    ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) (v z))
  let g₂ := (2 : ℝ) • ∑ j : Fin 2, (P t θ).adjoint
    (covD (leftOperatorAct D) (B t) j (P t) θ (planePartialV j v z))
  let g₃ := (P t θ).adjoint (Proofs.curvatureHeatPotential S S.bracket (B t) θ (Q θ))
  let S₁ := (planeSq z / 4) • diagBlock (X ∘ₗ X) (v z)
  let S₂ := diagBlock X (planeAngularV v z)
  let S₃ := (2 : ℝ) • rotBlock X (v z)
  let g₄ := S₃ + S₁ + S₂
  let G₀ := g₁ + g₂ + g₃ - g₄
  have hG₀ : ‖G₀‖ ≤ C * Cᵥ * ((3 + 2 / (2 * c)) + 4 * (1 + 4 / (2 * c))) * W₀ := by
    let ℓ := ∑ j : Fin 2, |z j|
    have hℓ₀ : 0 ≤ ℓ := Finset.sum_nonneg fun i _ => abs_nonneg (z i)
    have hℓ : ℓ ≤ 2 * ‖z‖ := by
      have hCoord (j : Fin 2) : |z j| ≤ ‖z‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j
      rw [show ℓ = |z 0| + |z 1| from Fin.sum_univ_two _]
      linarith only [hCoord 0, hCoord 1]
    have h := hInterior t ht ht₁ z hz₁ hzCell hψlocal (Q θ) (fun j => planePartialV j v z)
    change ‖g₁ + g₂ + g₃ - (S₃ + S₁ +
      diagBlock X ((-z 1) • planePartialV 0 v z + z 0 • planePartialV 1 v z))‖ ≤
      C * ((t + ℓ) * ‖v z‖ +
        (t + ℓ ^ 2) * (‖planePartialV 0 v z‖ + ‖planePartialV 1 v z‖)) at h
    rw [← planeAngularV_eq_partials (hdv z)] at h
    have hAbs := weighted_mehlerColumn_le_gaussian ht.1 ht₁ hc hcr z hℓ₀ hℓ
      hCᵥ (norm_nonneg e) hv₀ (hv₁ 0) (hv₁ 1)
    exact h.trans ((mul_le_mul_of_nonneg_left hAbs hC).trans_eq (by dsimp only [W₀, L, G]; ring))
  obtain ⟨hχ₀, hχP, hχL, hχA⟩ := hCutoff z hz
  let R₁ := ∑ j : Fin 2, (2 * planePartial j χ z) • planePartialV j d z
  let R₂ := planeLap χ z • d z
  let R₃ := planeAngularV χ z • diagBlock X (d z)
  have hCutoffTerms : ‖R₁ + R₂ + R₃‖ ≤ K₁ * W := by
    by_cases hzδ : δ ≤ ‖z‖
    swap
    · obtain ⟨hP, hLap, hAng⟩ := planeCutoffDerivatives_eq_zero_of_eventually_const
        hχ (hχflat z (lt_of_not_ge hzδ))
      simpa only [R₁, R₂, R₃, hP, hLap, hAng, mul_zero, zero_smul,
        Finset.sum_const_zero, add_zero, norm_zero] using mul_nonneg hK₁ hW
    have hExp {a : ℝ} (ha : 4 * c ≤ a) :
        Real.exp (-(a * ‖z‖ ^ 2 / t)) ≤ E * G := by
      have hzδ₂ := pow_le_pow_left₀ hδ hzδ 2
      have h : c * δ ^ 2 + c * planeSq z ≤ a * ‖z‖ ^ 2 := calc
        _ ≤ c * ‖z‖ ^ 2 + c * (2 * ‖z‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hzδ₂ hc.le)
            (mul_le_mul_of_nonneg_left (planeSq_le_twice_sq_norm z) hc.le)
        _ = (3 * c) * ‖z‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [ha, hc.le]) (sq_nonneg _)
      dsimp only [E, G]
      rw [← Real.exp_add, ← neg_add, ← add_div]
      exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right h ht.1.le))
    have hScale {A a p : ℝ} (hAK : A ≤ K) (hp₀ : 0 ≤ p) (hp : p ≤ L₀ + L₁)
        (ha : 4 * c ≤ a) :
        A * (p * Real.exp (-(a * ‖z‖ ^ 2 / t))) * ‖e‖ ≤ K * W := by
      calc
        _ ≤ K * ((L₀ + L₁) * (E * G)) * ‖e‖ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul hAK ?_ ?_ hK) (norm_nonneg _)
          · exact mul_le_mul hp (hExp ha) (Real.exp_nonneg _) (add_nonneg h₀ h₁)
          · exact mul_nonneg hp₀ (Real.exp_nonneg _)
        _ = _ := by dsimp only [W]; ring
    have hv : ‖v z‖ ≤ K * W :=
      hv₀.trans (hScale hCvK h₀ (le_add_of_nonneg_right h₁) hcr)
    have hvP (j : Fin 2) : ‖planePartialV j v z‖ ≤ K * W :=
      (hv₁ j).trans (hScale hCvK (add_nonneg h₀ h₁) le_rfl hcr)
    have hf : ‖f z‖ ≤ K * W :=
      hf₀.trans (hScale hCsK h₀ (le_add_of_nonneg_right h₁) hc₈)
    have hfP (j : Fin 2) : ‖planePartialV j f z‖ ≤ K * W :=
      (hf₁ j).trans (hScale hCsK h₁ (le_add_of_nonneg_left h₀) hc₈)
    have hd : ‖d z‖ ≤ 2 * (K * W) := by
      exact (norm_sub_le _ _).trans ((add_le_add hv hf).trans_eq (by ring))
    have hdP (j : Fin 2) : ‖planePartialV j d z‖ ≤ 2 * (K * W) := by
      change ‖planePartialV j (fun w => v w - f w) z‖ ≤ _
      rw [planePartialV_sub hdv hdf]
      exact (norm_sub_le _ _).trans ((add_le_add (hvP j) (hfP j)).trans_eq (by ring))
    have hR₁ : ‖R₁‖ ≤ 8 * K ^ 2 * W := by
      have h (j : Fin 2) : ‖(2 * planePartial j χ z) • planePartialV j d z‖ ≤
          (2 * K) * (2 * (K * W)) := by
        rw [norm_smul, norm_mul]
        have hχj := (hχP j).trans hCχK
        have hh : ‖(2 : ℝ)‖ * ‖planePartial j χ z‖ ≤ 2 * K := by
          rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left hχj zero_le_two
        exact mul_le_mul hh (hdP j) (norm_nonneg _) (mul_nonneg zero_le_two hK)
      simp only [R₁, Fin.sum_univ_two]
      exact ((norm_add_le _ _).trans (add_le_add (h 0) (h 1))).trans_eq (by ring)
    have hR₂ : ‖R₂‖ ≤ 2 * K ^ 2 * W := by
      dsimp only [R₂]
      rw [norm_smul]
      exact (mul_le_mul (hχL.trans hCχK) hd (norm_nonneg _) hK).trans_eq (by ring)
    have hR₃ : ‖R₃‖ ≤ 2 * K ^ 3 * W := by
      dsimp only [R₃]
      rw [norm_smul, ← diagBlockCLM_apply]
      exact (mul_le_mul (hχA.trans hCχK) (((diagBlockCLM X).le_opNorm (d z)).trans
        (mul_le_mul hCDK hd (norm_nonneg _) hK)) (norm_nonneg _) hK).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hR₁ hR₂)) hR₃)).trans_eq (by dsimp only [K₁]; ring)
  have hResidual : g = χ z • G₀ - R₁ - R₂ - R₃ := by
    simpa only [G₀, g₁, g₂, g₃, g₄, S₁, S₂, S₃, R₁, R₂, R₃,
      Proofs.curvatureHeatPotential_apply, map_smul]
      using deriv_localizedMehlerTimeZeroRemainder_sub_stationaryPhasedOpV
        S ht hB hq y e hψ hρ hψρ hχ z hplateau
  have hMain : ‖χ z • G₀‖ ≤ K₀ * W₀ := by
    rw [norm_smul]
    exact (mul_le_mul (hχ₀.trans hCχK) hG₀ (norm_nonneg _) hK).trans_eq
      (by dsimp only [K₀]; ring)
  rw [hResidual, show χ z • G₀ - R₁ - R₂ - R₃ = χ z • G₀ - (R₁ + R₂ + R₃) by abel]
  calc
    _ ≤ K₀ * W₀ + K₁ * W := (norm_sub_le _ _).trans (add_le_add hMain hCutoffTerms)
    _ ≤ max K₀ K₁ * W₀ + max K₀ K₁ * W :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hW₀)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hW)
    _ = _ := by dsimp only [W₀, W, L, L₀, L₁, E, G]; ring

/-- The localized forcing has an integrable Gaussian bound for a smooth cutoff. -/
theorem exists_norm_localizedMehlerTimeZeroResidual_le_gaussian
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ t ∈ Ioo 0 T, t ≤ 1 → ∀ z : Fin 2 → ℝ, ∀ e : OneFormVal 𝔤,
        let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
        let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
        let g := deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z
        ‖g‖ ≤ C * (((t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) *
          Real.exp (-(c * planeSq z / t))) * ‖e‖) := by
  obtain ⟨c, C, hc, hc₄, hC, h⟩ :=
    exists_norm_localizedMehlerTimeZeroResidual_le_gaussian_with_cutoff_radius
      S hT hB hq y hψ hρ hψρ hχ hχs hplateau (δ := 0) le_rfl
      (fun z hz => ((norm_nonneg z).not_gt hz).elim)
  refine ⟨c, 2 * C, hc, hc₄, mul_nonneg zero_le_two hC, fun t ht ht₁ z e => ?_⟩
  have hg := h t ht ht₁ z e
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, neg_zero, Real.exp_zero,
    mul_one] at hg
  have hL : t ^ (-(1 / 2) : ℝ) ≤ t ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ (by norm_num)
  have hSum : t ^ (-(1 / 2) : ℝ) + (t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) ≤
      2 * (t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) := by
    linarith only [hL, Real.rpow_nonneg ht.1.le (-(3 / 2) : ℝ)]
  exact hg.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSum (Real.exp_nonneg _))
      (norm_nonneg e)) hC).trans_eq (by ring))

/-- For a cutoff equal to one near the pole, the actual localized forcing
is of order `t⁻¹ᐟ²` against a Gaussian for each fixed smooth background. -/
theorem exists_norm_localizedMehlerTimeZeroResidual_le_gaussian_of_cutoff_eq_one
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hχ : ContDiff ℝ 2 χ) (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1)
    {δ : ℝ} (hδ : 0 < δ) (hχone : ∀ z, ‖z‖ < δ → χ z = 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ t ∈ Ioo 0 T, t ≤ 1 → ∀ z : Fin 2 → ℝ, ∀ e : OneFormVal 𝔤,
        let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
        let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
        let g := deriv (fun r => u r z) t - stationaryPhasedOpV X (u t) z
        ‖g‖ ≤ C * ((t ^ (-(1 / 2) : ℝ) * Real.exp (-(c * planeSq z / t))) * ‖e‖) := by
  have hFlat (z : Fin 2 → ℝ) (hz : ‖z‖ < δ) : χ =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hz] with w hw
    exact hχone w hw
  obtain ⟨c, C, hc, hc₄, hC, h⟩ :=
    exists_norm_localizedMehlerTimeZeroResidual_le_gaussian_with_cutoff_radius
      S hT hB hq y hψ hρ hψρ hχ hχs hplateau hδ.le hFlat
  let A := 2 / ((c / 2) * δ ^ 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨c, C * (1 + A), hc, hc₄, mul_nonneg hC (add_nonneg zero_le_one hA), ?_⟩
  intro t ht ht₁ z e
  have hAnnulus := rpow_mul_gaussian_le_of_separated (r := δ) ht.1 ht₁ (half_pos hc) hδ le_rfl
  rw [show 2 * (c / 2) = c by ring] at hAnnulus
  have hExp : Real.exp (-((c / 2) * δ ^ 2 / t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (mul_nonneg (half_pos hc).le (sq_nonneg _)) ht.1.le))
  have hCut : (t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) *
      Real.exp (-(c * δ ^ 2 / t)) ≤ A * t ^ (-(1 / 2) : ℝ) :=
    hAnnulus.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hExp (mul_nonneg hA (Real.rpow_nonneg ht.1.le _)))
  have hSum : t ^ (-(1 / 2) : ℝ) + (t ^ (-1 : ℝ) + t ^ (-(3 / 2) : ℝ)) *
      Real.exp (-(c * δ ^ 2 / t)) ≤ (1 + A) * t ^ (-(1 / 2) : ℝ) :=
    (add_le_add le_rfl hCut).trans_eq (by ring)
  exact (h t ht ht₁ z e).trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSum (Real.exp_nonneg _))
      (norm_nonneg e)) hC).trans_eq (by ring))

/-- The actual localized remainder has Gaussian decay with a short-time
gain over the time-zero kernel's `t⁻¹` size. -/
theorem exists_norm_localizedMehlerTimeZeroRemainder_le_gaussian
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : ContDiff ℝ 2 χ)
    (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ b ∈ Ioo 0 T, b ≤ 1 → ∀ x : Fin 2 → ℝ, ∀ e : OneFormVal 𝔤,
        let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
        let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
        ‖u b x‖ ≤ (Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
          Real.exp (-(c * planeSq x / b))) * (C * ‖e‖ * (b + 2 * √b)) := by
  obtain ⟨c, C, hc, hc₄, hC, hg⟩ :=
    exists_norm_localizedMehlerTimeZeroResidual_le_gaussian S hT hB hq y hψ hρ hψρ hχ
      hχs hplateau
  refine ⟨c, C, hc, hc₄, hC, fun b hb hb₁ x e => ?_⟩
  let m (s : ℝ) := (C * ‖e‖) * (1 + s ^ (-(1 / 2) : ℝ))
  have hHalf : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hm : IntervalIntegrable m volume 0 b := (intervalIntegrable_const.add hHalf).const_mul _
  have hm₀ (s : ℝ) (hs : s ∈ Ioo 0 b) : 0 ≤ m s := by
    have hpow := Real.rpow_nonneg hs.1.le (-(1 / 2) : ℝ)
    dsimp only [m]
    positivity
  have hIntHalf : (∫ s in (0 : ℝ)..b, s ^ (-(1 / 2) : ℝ)) = 2 * √b := by
    rw [integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
    norm_num [Real.zero_rpow]
    ring
  have hInt : (∫ s in (0 : ℝ)..b, m s) = C * ‖e‖ * (b + 2 * √b) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const hHalf, intervalIntegral.integral_const, hIntHalf]
    simp
  have hBound := norm_localizedMehlerTimeZeroRemainder_le_of_gaussian_residual S hB hq y e hψ
    hρ hψρ hψ0 hχ hχs hχ0 hc hc₄ hb hm hm₀ x
  rw [← hInt]
  apply hBound
  intro s hs z
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans hb.2⟩
  refine (hg s hsT (hs.2.le.trans hb₁) z e).trans_eq ?_
  have hPow₀ : s ^ (-1 : ℝ) * s = 1 := by
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hs.1.ne']
  have hPow₁ : s ^ (-(3 / 2) : ℝ) * s = s ^ (-(1 / 2) : ℝ) := by
    calc
      _ = s ^ (-(3 / 2) : ℝ) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs.1]; norm_num
  have hPow : s ^ (-1 : ℝ) + s ^ (-(3 / 2) : ℝ) = (1 + s ^ (-(1 / 2) : ℝ)) / s :=
    (eq_div_iff hs.1.ne').mpr (by rw [add_mul, hPow₀, hPow₁])
  rw [hPow]
  dsimp only [m]
  ring

/-- If the cutoff equals one near the pole, the localized remainder gains
`b ^ (3 / 2)` over the Gaussian kernel profile for a fixed smooth background. -/
theorem exists_norm_localizedMehlerTimeZeroRemainder_le_gaussian_of_cutoff_eq_one
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : ContDiff ℝ 2 χ)
    (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10))
    (hplateau : ∀ z ∈ tsupport χ,
      ∀ᶠ x in 𝓝 (torusProj (y + z)), ψ (centredCellLift y x - y) = 1)
    {δ : ℝ} (hδ : 0 < δ) (hχone : ∀ z, ‖z‖ < δ → χ z = 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ 0 ≤ C ∧
      ∀ b ∈ Ioo 0 T, b ≤ 1 → ∀ x : Fin 2 → ℝ, ∀ e : OneFormVal 𝔤,
        let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
        let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
        ‖u b x‖ ≤ (Real.exp (2 * ‖X.toContinuousLinearMap‖ * b) / (4 * c * b) *
          Real.exp (-(c * planeSq x / b))) * (C * ‖e‖ * b ^ (3 / 2 : ℝ)) := by
  obtain ⟨c, C, hc, hc₄, hC, hg⟩ :=
    exists_norm_localizedMehlerTimeZeroResidual_le_gaussian_of_cutoff_eq_one
      S hT hB hq y hψ hρ hψρ hχ hχs hplateau hδ hχone
  have hχ0 : χ 0 = 1 := hχone 0 (by simpa only [norm_zero] using hδ)
  refine ⟨c, C * (2 / 3), hc, hc₄, mul_nonneg hC (by norm_num), ?_⟩
  intro b hb hb₁ x e
  let m (s : ℝ) := (C * ‖e‖) * s ^ (1 / 2 : ℝ)
  have hPower : IntervalIntegrable (fun s : ℝ => s ^ (1 / 2 : ℝ)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hm : IntervalIntegrable m volume 0 b := hPower.const_mul _
  have hm₀ (s : ℝ) (hs : s ∈ Ioo 0 b) : 0 ≤ m s :=
    mul_nonneg (mul_nonneg hC (norm_nonneg _)) (Real.rpow_nonneg hs.1.le _)
  have hInt : (∫ s in (0 : ℝ)..b, m s) = (C * (2 / 3)) * ‖e‖ * b ^ (3 / 2 : ℝ) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow]
    ring
  have hBound := norm_localizedMehlerTimeZeroRemainder_le_of_gaussian_residual S hB hq y e hψ
    hρ hψρ hψ0 hχ hχs hχ0 hc hc₄ hb hm hm₀ x
  rw [← hInt]
  apply hBound
  intro s hs z
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans hb.2⟩
  refine (hg s hsT (hs.2.le.trans hb₁) z e).trans_eq ?_
  have hPow : s ^ (1 / 2 : ℝ) / s = s ^ (-(1 / 2) : ℝ) := by
    calc
      _ = s ^ (1 / 2 : ℝ) / s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hs.1]; norm_num
  dsimp only [m]
  rw [mul_div_assoc (C * ‖e‖) (s ^ (1 / 2 : ℝ)) s, hPow]
  ring

end YangMillsGlobal

end
