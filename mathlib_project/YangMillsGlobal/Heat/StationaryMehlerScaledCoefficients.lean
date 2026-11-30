/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerSecondOrder
public import YangMillsGlobal.Heat.StationaryMehlerCurvatureRotation

import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.StationaryMehlerAngularCancellation
import YangMillsGlobal.Heat.StationaryMehlerQuantitativeMajorants
import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Scaled coefficients in the actual near-Yang–Mills Mehler forcing -/

public section

open Filter Set
open scoped ContDiff Topology

namespace YangMillsGlobal

/-- Absorb the displacement polynomial of the scaled Mehler coefficients
by reducing the Gaussian rate by a factor of three. -/
theorem mehler_scaled_displacement_gaussian_le {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (z : Fin 2 → ℝ) :
    let σ := (∑ j : Fin 2, |z j|) / Real.sqrt t
    let p := 1 + σ + σ ^ 2
    p ^ 2 * Real.exp (-(3 * c * planeSq z / t)) ≤
      (2 * (1 + 2 / c)) ^ 2 * Real.exp (-(c * planeSq z / t)) := by
  intro σ p
  let x := c * planeSq z / t
  let K := 2 * (1 + 2 / c)
  have hσ : 0 ≤ σ := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hx : 0 ≤ x := by dsimp only [x, planeSq]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hSquare : (∑ j : Fin 2, |z j|) ^ 2 ≤ 2 * planeSq z := by
    rw [Fin.sum_univ_two]
    unfold planeSq
    nlinarith only [sq_nonneg (|z 0| - |z 1|), sq_abs (z 0), sq_abs (z 1)]
  have hσx : σ ^ 2 ≤ (2 / c) * x := calc
    _ = (∑ j : Fin 2, |z j|) ^ 2 / t := by
      dsimp only [σ]
      rw [div_pow, Real.sq_sqrt ht.le]
    _ ≤ 2 * planeSq z / t := div_le_div_of_nonneg_right hSquare ht.le
    _ = _ := by dsimp only [x]; field_simp
  have hBound : p ≤ K * Real.exp x := calc
    _ ≤ 2 * (1 + σ ^ 2) := by dsimp only [p]; nlinarith only [sq_nonneg (σ - 1)]
    _ ≤ 2 * (1 + (2 / c) * x) := by gcongr
    _ ≤ K * (1 + x) := by
      dsimp only [K]
      nlinarith only [hx, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      simpa only [add_comm] using Real.add_one_le_exp x) hK
  have hExponent : -(3 * c * planeSq z / t) = -(3 * x) := by dsimp only [x]; ring
  rw [hExponent]
  calc
    _ ≤ (K * Real.exp x) ^ 2 * Real.exp (-(3 * x)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hBound 2) (Real.exp_nonneg _)
    _ = K ^ 2 * Real.exp (-x) := by
      rw [mul_pow, mul_assoc, pow_two (Real.exp x), ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

private theorem mehler_normalized_ray_coefficients {t T d Υ : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hd : 0 ≤ d) (hΥ : 0 ≤ Υ) :
    let σ := d / Real.sqrt t
    let a := Υ / Real.sqrt T
    let b := Υ / T
    t * a + (t * d * b + d ^ 2 * a) ≤ Real.sqrt t * Υ * (1 + σ + σ ^ 2) ∧
      d * a ≤ σ * Υ ∧ t * b + d * a ≤ Υ * (1 + σ) := by
  intro σ a b
  have hT : 0 < T := ht.trans_le htT
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hS : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hσ : 0 ≤ σ := div_nonneg hd hs.le
  have he : Real.sqrt t * σ = d := by
    rw [show σ = d / Real.sqrt t from rfl, mul_comm, div_mul_cancel₀ _ hs.ne']
  have hsma : Real.sqrt t * a ≤ Υ := by
    calc
      _ = Υ * (Real.sqrt t / Real.sqrt T) := by dsimp only [a]; ring
      _ ≤ Υ * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hS).2 (Real.sqrt_le_sqrt htT)) hΥ
      _ = _ := mul_one _
  have hta : t * a ≤ Real.sqrt t * Υ := by
    calc
      _ = Real.sqrt t * (Real.sqrt t * a) := by
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt ht.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsma hs.le
  have htb : t * b ≤ Υ := by
    calc
      _ = Υ * (t / T) := by dsimp only [b]; ring
      _ ≤ Υ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hT).2 htT) hΥ
      _ = _ := mul_one _
  have hda : d * a ≤ σ * Υ := by
    calc
      _ = σ * (Real.sqrt t * a) := by rw [← he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsma hσ
  have htdb : t * d * b ≤ Real.sqrt t * Υ * σ := by
    calc
      _ = d * (t * b) := by ring
      _ ≤ d * Υ := mul_le_mul_of_nonneg_left htb hd
      _ = _ := by rw [← he]; ring
  have hdda : d ^ 2 * a ≤ Real.sqrt t * Υ * σ ^ 2 := by
    calc
      _ = d * (d * a) := by ring
      _ ≤ d * (σ * Υ) := mul_le_mul_of_nonneg_left hda hd
      _ = _ := by rw [← he]; ring
  exact ⟨(add_le_add hta (add_le_add htdb hdda)).trans_eq (by ring),
    hda, (add_le_add htb hda).trans_eq (by ring)⟩

private theorem mehler_scaled_second_order_le {t Υ Φ R σ A D m da : ℝ}
    (ht : 0 < t) (hΥ : 0 ≤ Υ) (hΦ : 0 ≤ Φ) (hR : 0 ≤ R) (hσ : 0 ≤ σ)
    (hm₀ : 0 ≤ m) (hD₀ : 0 ≤ D) (hD : D ≤ A)
    (hA : A ≤ R * Real.sqrt t * Υ * (1 + σ + σ ^ 2))
    (hm : m ≤ R * Real.sqrt t * Φ * σ) (hda : da ≤ σ * Υ) :
    R * da / 2 + 2 * D * (m + D) + (4 * A * (D + m / 2) + 4 * m * D + R * da) / 3
      ≤ (R + 4 * R ^ 2 + (10 / 3) * R ^ 2) *
        (Υ * (1 + t * Φ + t * Υ) * (1 + σ + σ ^ 2) ^ 2) := by
  let P := 1 + σ + σ ^ 2
  let Y := 1 + t * Φ + t * Υ
  have hA₀ : 0 ≤ A := hD₀.trans hD
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hP₁ : 1 ≤ P := by dsimp only [P]; linarith only [hσ, sq_nonneg σ]
  have hσP : σ ≤ P := by dsimp only [P]; linarith only [sq_nonneg σ]
  have hPP : P ≤ P ^ 2 := by
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hP₁ hP
  have hRP : 0 ≤ R * Real.sqrt t * Υ * P := by positivity
  have hY₁ : 1 ≤ Y := by
    dsimp only [Y]
    linarith only [mul_nonneg ht.le hΦ, mul_nonneg ht.le hΥ]
  have hYΦ : t * Φ ≤ Y := by
    dsimp only [Y]
    linarith only [mul_nonneg ht.le hΥ]
  have hYΥ : t * Υ ≤ Y := by
    dsimp only [Y]
    linarith only [mul_nonneg ht.le hΦ]
  have hTerm₁ : R * da ≤ R * (Υ * Y * P ^ 2) := by
    refine mul_le_mul_of_nonneg_left (hda.trans ?_) hR
    calc
      _ ≤ P ^ 2 * Υ := mul_le_mul_of_nonneg_right (hσP.trans hPP) hΥ
      _ = (Υ * 1) * P ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY₁ hΥ) (sq_nonneg _)
  have hTerm₂ : A * m ≤ R ^ 2 * (Υ * Y * P ^ 2) := by
    calc
      _ ≤ (R * Real.sqrt t * Υ * P) * (R * Real.sqrt t * Φ * σ) :=
        mul_le_mul hA hm hm₀ hRP
      _ = R ^ 2 * (Υ * (Real.sqrt t ^ 2 * Φ) * (P * σ)) := by ring
      _ ≤ _ := by
        rw [Real.sq_sqrt ht.le, pow_two P]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left hYΦ hΥ)
            (mul_le_mul_of_nonneg_left hσP hP) (mul_nonneg hP hσ)
            (mul_nonneg hΥ (zero_le_one.trans hY₁))) (sq_nonneg R)
  have hTerm₃ : A ^ 2 ≤ R ^ 2 * (Υ * Y * P ^ 2) := by
    calc
      _ ≤ (R * Real.sqrt t * Υ * P) ^ 2 := pow_le_pow_left₀ hA₀ hA 2
      _ = R ^ 2 * (Υ * (Real.sqrt t ^ 2 * Υ) * P ^ 2) := by ring
      _ ≤ _ := by
        rw [Real.sq_sqrt ht.le]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYΥ hΥ) (sq_nonneg P))
          (sq_nonneg R)
  have hRda : R * da ≤ R * (Υ * Y * P ^ 2) := hTerm₁
  calc
    _ ≤ R * da / 2 + 2 * A * (m + A) +
        (4 * A * (A + m / 2) + 4 * m * A + R * da) / 3 := by gcongr
    _ = (5 / 6) * (R * da) + 4 * (A * m) + (10 / 3) * A ^ 2 := by ring
    _ ≤ R * (Υ * Y * P ^ 2) + 4 * (R ^ 2 * (Υ * Y * P ^ 2)) +
        (10 / 3) * (R ^ 2 * (Υ * Y * P ^ 2)) :=
      add_le_add (add_le_add
        ((mul_le_mul_of_nonneg_left hRda (by norm_num)).trans
          (mul_le_of_le_one_left (by positivity) (by norm_num)))
        (mul_le_mul_of_nonneg_left hTerm₂ (by norm_num)))
        (mul_le_mul_of_nonneg_left hTerm₃ (by norm_num))
    _ = _ := by dsimp only [Y, P]; ring

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Interior coefficient estimate for the actual time-zero Mehler forcing (TeX L5946–5962).
The curvature bounds are normalized at the slab length. The term involving
`w` is expressed in terms of ordinary derivatives in the inverse frame. -/
theorem norm_localizedMehler_interiorForcing_le_scaled_of_skewAction
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkewAct : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (ht : t ∈ Ioo 0 T) (y z : Fin 2 → ℝ)
    (hz : ∀ j, |z j| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψlocal : ∀ᶠ w in 𝓝 z, ψ w = 1)
    {Υ Φ : ℝ} (hΥ : 0 ≤ Υ) (hΦ : 0 ≤ Φ)
    (hGrad : ∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
      ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ)
    (hTime : ∀ r ∈ Ioo 0 T, ∀ x, T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ)
    (hPole : ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ)
    (Q : OneFormVal E) (w : Fin 2 → OneFormVal E) :
    let _ : CompleteSpace (OneFormVal E) := FiniteDimensional.complete ℝ (OneFormVal E)
    let D := oneFormDiagonalAction act
    let P := fun r => localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew act hSkewAct) hB.1.continuousOn ψ y r
    let θ := torusProj (y + z)
    let v := (P t θ).adjoint Q
    let X := act (curvature S (B 0) (torusProj y) 0 1)
    let σ := (∑ j : Fin 2, |z j|) / Real.sqrt t
    let p := 1 + σ + σ ^ 2
    let R := ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (E := 𝔤)
      (F := OneFormVal E →L[ℝ] OneFormVal E) D.toContinuousBilinearMap
    let C := R + 4 * R ^ 2 + (10 / 3) * R ^ 2 + 2 * ‖act.toContinuousBilinearMap‖
    ‖-(P t θ).adjoint
        ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v) +
      (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
        (covD (leftOperatorAct D) (B t) j (P t) θ (w j))) +
      (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ Q) -
      ((2 : ℝ) • rotBlock X v + (planeSq z / 4) • diagBlock (X ∘ₗ X) v +
        diagBlock X ((-z 1) • w 0 + z 0 • w 1))‖ ≤
      C * (Υ * (1 + t * Φ + t * Υ) * p ^ 2) * ‖v‖ +
        R * (Real.sqrt t * Υ * p) * (‖w 0‖ + ‖w 1‖) := by
  intro _ D P θ v X σ p R C
  let hSkew := oneFormDiagonalAction_inner_skew act hSkewAct
  let F₀ := curvature S (B 0) (torusProj y) 0 1
  let a := Υ / Real.sqrt T
  let b := Υ / T
  let d := ∑ j : Fin 2, |z j|
  let Z := t * d * b + d ^ 2 * a
  let A := R * (t * a + Z)
  let D₀ := R * (t * a / 2 + Z / 3)
  let m := d * ‖D.toContinuousBilinearMap F₀‖
  let H := Υ * (1 + t * Φ + t * Υ) * p ^ 2
  have hR : 0 ≤ R := by
    dsimp only [R]
    unfold ContinuousLinearMap.opNorm
    exact Real.sInf_nonneg fun _ => And.left
  have hT : 0 < T := ht.1.trans ht.2
  have ht₀ : 0 ≤ t := ht.1.le
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have ha₀ : 0 ≤ a := div_nonneg hΥ hsT.le
  have hb₀ : 0 ≤ b := div_nonneg hΥ hT.le
  have hd₀ : 0 ≤ d := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hσ₀ : 0 ≤ σ := div_nonneg hd₀ (Real.sqrt_nonneg _)
  have hZ₀ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hm₀ : 0 ≤ m := by
    dsimp only [m]
    rw [ContinuousLinearMap.norm_def]
    exact mul_nonneg hd₀ (Real.sInf_nonneg fun _ => And.left)
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hDA : D₀ ≤ A := mul_le_mul_of_nonneg_left (add_le_add
    (div_le_self (mul_nonneg ht₀ ha₀) (by norm_num))
    (div_le_self hZ₀ (by norm_num))) hR
  have hBt (r : ℝ) (hr : r ∈ Ioc 0 t) (x : Torus2) (j : Fin 2) :
      ‖deriv (fun s => B s x) r j‖ ≤ a := by
    have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_lt ht.2⟩
    have hrI : r ∈ interior (Icc 0 T) := by simpa only [interior_Icc] using hrT
    refine (Proofs.norm_deriv_le_covariantGradient_curvature01_of_isYMFlowOn S hB hrI x j).trans ?_
    exact (le_div_iff₀ hsT).2 (by simpa only [mul_comm] using hGrad r hrT x)
  have hFt (r : ℝ) (hr : r ∈ Ioc 0 t) (x : Torus2) :
      ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ b :=
    (le_div_iff₀ hT).2 (by simpa only [mul_comm] using hTime r ⟨hr.1, hr.2.trans_lt ht.2⟩ x)
  have hFx (r : ℝ) (hr : r ∈ Ioc 0 t) (x : Torus2) (j : Fin 2) :
      ‖covD S.bracket (B r) j (fun u => curvature S (B r) u 0 1) x‖ ≤ a := by
    refine (PiLp.norm_apply_le (covariantGradient S.bracket (B r)
      (fun u => curvature S (B r) u 0 1) x) j).trans ?_
    exact (le_div_iff₀ hsT).2
      (by simpa only [mul_comm] using hGrad r ⟨hr.1, hr.2.trans_lt ht.2⟩ x)
  have hBracket (u u' : 𝔤) :
      D.toContinuousBilinearMap (S.bracket u u') =
        (D.toContinuousBilinearMap u).comp (D.toContinuousBilinearMap u') -
          (D.toContinuousBilinearMap u').comp (D.toContinuousBilinearMap u) := by
    apply ContinuousLinearMap.ext
    intro e
    apply PiLp.ext
    intro j
    exact hLie u u' (e j)
  obtain ⟨hScaled, hda, hbda⟩ := mehler_normalized_ray_coefficients ht.1 ht.2.le hd₀ hΥ
  have hA : A ≤ R * Real.sqrt t * Υ * p :=
    (mul_le_mul_of_nonneg_left hScaled hR).trans_eq (by ring)
  have hm : m ≤ R * Real.sqrt t * Φ * σ := by
    have hFop : ‖D.toContinuousBilinearMap F₀‖ ≤ R * ‖F₀‖ := by
      have h := ContinuousLinearMap.le_opNorm (σ₁₂ := RingHom.id ℝ) (E := 𝔤)
        (F := OneFormVal E →L[ℝ] OneFormVal E) D.toContinuousBilinearMap F₀
      rw [ContinuousLinearMap.norm_def (σ₁₂ := RingHom.id ℝ) (E := 𝔤)
        (F := OneFormVal E →L[ℝ] OneFormVal E) D.toContinuousBilinearMap] at h
      simpa only [R, ContinuousLinearMap.opNorm] using h
    have hF : ‖D.toContinuousBilinearMap F₀‖ ≤ R * Φ :=
      hFop.trans (mul_le_mul_of_nonneg_left hPole hR)
    have he : Real.sqrt t * σ = d := by
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
      rw [show σ = d / Real.sqrt t from rfl, mul_comm, div_mul_cancel₀ _ hs.ne']
    calc
      _ ≤ d * (R * Φ) := mul_le_mul_of_nonneg_left hF hd₀
      _ = _ := by rw [← he]; ring
  let g₁ := -(P t θ).adjoint
    ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v)
  let g₂ := (2 : ℝ) • ∑ j : Fin 2, (P t θ).adjoint
    (covD (leftOperatorAct D) (B t) j (P t) θ (w j))
  let g₃ := (2 : ℝ) • (P t θ).adjoint (curvAct S act (B t) θ Q)
  let S₁ := (planeSq z / 4) • diagBlock (X ∘ₗ X) v
  let S₂ := diagBlock X ((-z 1) • w 0 + z 0 • w 1)
  let S₃ := (2 : ℝ) • rotBlock X v
  have h₁ : ‖g₁ - S₁‖ ≤ (R + 4 * R ^ 2 + (10 / 3) * R ^ 2) * H * ‖v‖ := by
    have ht' : t ∈ Ioo 0 (T - 0) := by simpa only [sub_zero] using ht
    have h := norm_adjoint_apply_timeDerivative_sub_covLap_add_stationarySquare_le
      S D hSkew hBracket hB y ht' v hψ hρ hψρ hz hψlocal
      (by simpa only [zero_add] using hBt) (by simpa only [zero_add] using hFt)
      (by simpa only [zero_add] using hFx)
    simp only [zero_add] at h
    have hModel : D.toContinuousBilinearMap F₀ (D.toContinuousBilinearMap F₀ v) =
        diagBlock (X ∘ₗ X) v := by
      apply PiLp.ext
      intro i
      rfl
    change ‖(P t θ).adjoint
        ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v) +
        (planeSq z / 4) • D.toContinuousBilinearMap F₀ (D.toContinuousBilinearMap F₀ v)‖ ≤
      (R * d * a / 2 + 2 * D₀ * (m + D₀) +
        (4 * A * (D₀ + m / 2) + 4 * m * D₀ + R * d * a) / 3) * ‖v‖ at h
    rw [hModel] at h
    dsimp only [g₁, S₁]
    rw [sub_eq_add_neg, ← neg_add, norm_neg]
    have hScale := mehler_scaled_second_order_le ht.1 hΥ hΦ hR hσ₀ hm₀ hD₀ hDA hA hm hda
    rw [mul_assoc R d a] at h
    exact h.trans (mul_le_mul_of_nonneg_right hScale (norm_nonneg _))
  have h₂ : ‖g₂ - S₂‖ ≤ R * (Real.sqrt t * Υ * p) * (‖w 0‖ + ‖w 1‖) := by
    have h := norm_localizedMehler_firstOrder_sub_angular_le_of_skewAction
      S act hSkewAct hLie hB ht y z hz hψ hρ hψρ hψlocal hBt hFt hFx w
    change ‖g₂ - S₂‖ ≤ R * (t * a + 2 * Z / 3) * (‖w 0‖ + ‖w 1‖) at h
    have hZ : 2 * Z / 3 ≤ Z := by linarith only [hZ₀]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hZ).trans hScaled) hR) (by positivity))
  have h₃ : ‖g₃ - S₃‖ ≤ 2 * ‖act.toContinuousBilinearMap‖ * H * ‖v‖ := by
    have h := norm_localizedMehler_curvature_sub_rotation_le_of_skewAction
      S act hSkewAct hLie hB ht y z hz hψlocal.self_of_nhds hFt hFx Q
    have hp : 0 ≤ p := by dsimp only [p]; positivity
    have hp₁ : 1 ≤ p := by dsimp only [p]; linarith only [hσ₀, sq_nonneg σ]
    have he : 1 + σ ≤ p ^ 2 := calc
      _ ≤ p := le_add_of_nonneg_right (sq_nonneg σ)
      _ ≤ _ := by simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hp₁ hp
    have hFactor : 1 ≤ 1 + t * Φ + t * Υ := by
      linarith only [mul_nonneg ht₀ hΦ, mul_nonneg ht₀ hΥ]
    have hbd : t * b + d * a ≤ H := calc
      _ ≤ Υ * (1 + σ) := hbda
      _ ≤ Υ * p ^ 2 := mul_le_mul_of_nonneg_left he hΥ
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hΥ hFactor) (sq_nonneg p)
    dsimp only [g₃, S₃]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbd (by positivity)) (norm_nonneg _))
  have hSum : g₁ + g₂ + g₃ - (S₃ + S₁ + S₂) =
      ((g₁ - S₁) + (g₃ - S₃)) + (g₂ - S₂) := by abel
  change ‖g₁ + g₂ + g₃ - (S₃ + S₁ + S₂)‖ ≤ _
  rw [hSum]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₃)) h₂)).trans_eq
      (by dsimp only [H, C]; ring)

end SkewAction

/-- Interior coefficient estimate for the actual time-zero Mehler forcing (TeX L5946–5962).
The curvature bounds are normalized at the slab length. The term involving
`w` is expressed in terms of ordinary derivatives in the inverse frame. -/
theorem norm_localizedMehler_interiorForcing_le_scaled
    (S : YMHSetting n 𝔤 V) {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B) (ht : t ∈ Ioo 0 T) (y z : Fin 2 → ℝ)
    (hz : ∀ j, |z j| < Real.pi)
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψlocal : ∀ᶠ w in 𝓝 z, ψ w = 1)
    {Υ Φ : ℝ} (hΥ : 0 ≤ Υ) (hΦ : 0 ≤ Φ)
    (hGrad : ∀ r ∈ Ioo 0 T, ∀ x, Real.sqrt T *
      ‖covariantGradient S.bracket (B r) (fun u => curvature S (B r) u 0 1) x‖ ≤ Υ)
    (hTime : ∀ r ∈ Ioo 0 T, ∀ x, T * ‖deriv (fun s => curvature S (B s) x 0 1) r‖ ≤ Υ)
    (hPole : ‖curvature S (B 0) (torusProj y) 0 1‖ ≤ Φ)
    (Q : OneFormVal 𝔤) (w : Fin 2 → OneFormVal 𝔤) :
    let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
    let D := oneFormDiagonalAction S.bracket
    let P := fun r => localizedRayTransportOperator D
      (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left) hB.1.continuousOn ψ y r
    let θ := torusProj (y + z)
    let v := (P t θ).adjoint Q
    let X := S.bracket (curvature S (B 0) (torusProj y) 0 1)
    let σ := (∑ j : Fin 2, |z j|) / Real.sqrt t
    let p := 1 + σ + σ ^ 2
    let R := ‖D.toContinuousBilinearMap‖
    let C := R + 4 * R ^ 2 + (10 / 3) * R ^ 2 + 2 * ‖S.bracket.toContinuousBilinearMap‖
    ‖-(P t θ).adjoint
        ((deriv (fun r => P r θ) t - covLap (leftOperatorAct D) (B t) (P t) θ) v) +
      (2 : ℝ) • (∑ j : Fin 2, (P t θ).adjoint
        (covD (leftOperatorAct D) (B t) j (P t) θ (w j))) +
      (P t θ).adjoint (Proofs.curvatureHeatPotential S S.bracket (B t) θ Q) -
      ((2 : ℝ) • rotBlock X v + (planeSq z / 4) • diagBlock (X ∘ₗ X) v +
        diagBlock X ((-z 1) • w 0 + z 0 • w 1))‖ ≤
      C * (Υ * (1 + t * Φ + t * Υ) * p ^ 2) * ‖v‖ +
        R * (Real.sqrt t * Υ * p) * (‖w 0‖ + ‖w 1‖) := by
  have hNorm :
      ‖(oneFormDiagonalAction S.bracket).toContinuousBilinearMap‖ =
        ContinuousLinearMap.opNorm (σ₁₂ := RingHom.id ℝ) (E := 𝔤)
          (F := OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤)
          (oneFormDiagonalAction S.bracket).toContinuousBilinearMap := by
    rw [ContinuousLinearMap.norm_def, ContinuousLinearMap.opNorm]
  simpa only [Proofs.curvatureHeatPotential_apply, map_smul, hNorm] using
    norm_localizedMehler_interiorForcing_le_scaled_of_skewAction
      S S.bracket S.inner_bracket_left S.bracket_act hB ht y z hz hψ hρ hψρ hψlocal
      hΥ hΦ hGrad hTime hPole Q w

end YangMillsGlobal

end
