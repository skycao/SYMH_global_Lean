/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.StationaryMehlerGaussianWeights
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.TorusCalculus

import YangMillsGlobal.Prelim.CovariantCommutators

/-! # Quantitative ray majorants on a smooth Yang–Mills slab -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Yang–Mills equation controls the derivative of each connection component by
the covariant gradient of the independent curvature component. -/
theorem norm_deriv_le_covariantGradient_curvature01_of_isYMFlowOn
    (S : YMHSetting n 𝔤 V) {I : Set ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S I B) {t : ℝ} (ht : t ∈ interior I) (x : Torus2) (j : Fin 2) :
    ‖deriv (fun r => B r x) t j‖ ≤
      ‖covariantGradient S.bracket (B t) (fun z => curvature S (B t) z 0 1) x‖ := by
  rw [(hB.2 t ht x).deriv]
  exact (PiLp.norm_apply_le _ j).trans_eq (by
    rw [norm_neg, norm_covDivCurvature_eq_norm_covariantGradient_curvature01])

private theorem norm_curvature_component_le_curvature01
    (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) (i j : Fin 2) :
    ‖curvature S A x i j‖ ≤ ‖curvature S A x 0 1‖ := by
  fin_cases i <;> fin_cases j
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _
  · exact le_rfl
  · change ‖curvature S A x 1 0‖ ≤ ‖curvature S A x 0 1‖
    rw [curvature_swap S A x 0 1, norm_neg]
  · rw [curvature_self, norm_zero]
    exact norm_nonneg _

private theorem sqrt_mul_const_ray_majorant_le {T b Υ Φ d : ℝ}
    (hb : 0 < b) (hbT : b ≤ T) (hΥ : 0 ≤ Υ) (hΦ : 0 ≤ Φ) :
    Real.sqrt b * ((∫ _ in (0 : ℝ)..b, Υ / Real.sqrt T) +
        (d / Real.sqrt (3 * b)) * Real.sqrt (∫ _ in (0 : ℝ)..b, Φ ^ 2)) ≤
      b * Υ + Real.sqrt b * d * Φ / Real.sqrt 3 := by
  have hT : 0 < T := hb.trans_le hbT
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 three_pos
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hcurv : (d / Real.sqrt (3 * b)) * Real.sqrt (b * Φ ^ 2) = d * Φ / Real.sqrt 3 := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_mul hb.le, Real.sqrt_sq hΦ]
    field_simp [hsb.ne', hs3.ne']
  have htime : Real.sqrt b * (b * (Υ / Real.sqrt T)) ≤ b * Υ := calc
    _ = (b * Υ) * (Real.sqrt b / Real.sqrt T) := by ring
    _ ≤ (b * Υ) * 1 := mul_le_mul_of_nonneg_left
      ((div_le_one hsT).2 (Real.sqrt_le_sqrt hbT)) (mul_nonneg hb.le hΥ)
    _ = _ := mul_one _
  rw [hcurv, mul_add]
  exact add_le_add htime (le_of_eq (by ring))

private theorem normalized_ray_deriv_profile_le {b c r d ℓ L Υ Φ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hc : 0 < c) (hr : 0 ≤ r) (hd : d ≤ 2 * r)
    (hL : 0 ≤ L) (hΥ : 0 ≤ Υ) (hΦ : 0 ≤ Φ)
    (hℓ : Real.sqrt b * ℓ ≤ L * (b * Υ + Real.sqrt b * d * Φ / Real.sqrt 3)) :
    b ^ (-(3 / 2) : ℝ) * Real.exp (-(c * r ^ 2 / b)) +
        ℓ * (b ^ (-1 : ℝ) * Real.exp (-(c * r ^ 2 / b))) ≤
      b ^ (-(3 / 2) : ℝ) *
        ((1 + L * (b * Υ + (3 + 2 / (c / 2)) * b * Φ)) *
          Real.exp (-(c / 2 * r ^ 2 / b))) := by
  let g := Real.exp (-(c * r ^ 2 / b))
  let g' := Real.exp (-(c / 2 * r ^ 2 / b))
  let A := 3 + 2 / (c / 2)
  have hg : 0 ≤ g := Real.exp_nonneg _
  have hg' : g ≤ g' := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)) hb.le)
  have hdg : d * g ≤ A * Real.sqrt b * g' := by
    have h := add_displacement_mul_gaussian_le hb hb₁ (half_pos hc) hr hd
    rw [show 2 * (c / 2) = c by ring] at h
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) hg).trans h
  have hdiv : Φ / Real.sqrt 3 ≤ Φ := by
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 by norm_num)
    exact (div_le_iff₀ (Real.sqrt_pos.2 three_pos)).2 (le_mul_of_one_le_right hΦ hs3)
  have hcurv : (Real.sqrt b * d * Φ / Real.sqrt 3) * g ≤ (A * b * Φ) * g' := calc
    _ = (Real.sqrt b * (Φ / Real.sqrt 3)) * (d * g) := by ring
    _ ≤ (Real.sqrt b * (Φ / Real.sqrt 3)) * (A * Real.sqrt b * g') :=
      mul_le_mul_of_nonneg_left hdg (by positivity)
    _ ≤ (Real.sqrt b * Φ) * (A * Real.sqrt b * g') := by gcongr
    _ = _ := by
      calc
        _ = (A * Real.sqrt b ^ 2 * Φ) * g' := by ring
        _ = _ := by rw [Real.sq_sqrt hb.le]
  have hscaled : (1 + Real.sqrt b * ℓ) * g ≤ (1 + L * (b * Υ + A * b * Φ)) * g' := calc
    _ ≤ (1 + L * (b * Υ + Real.sqrt b * d * Φ / Real.sqrt 3)) * g :=
      mul_le_mul_of_nonneg_right (add_le_add_right hℓ 1) hg
    _ = g + L * ((b * Υ) * g + (Real.sqrt b * d * Φ / Real.sqrt 3) * g) := by ring
    _ ≤ g' + L * ((b * Υ) * g' + (A * b * Φ) * g') :=
      add_le_add hg' (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hg' (mul_nonneg hb.le hΥ)) hcurv) hL)
    _ = _ := by ring
  have hp : b ^ (-(3 / 2) : ℝ) * Real.sqrt b = b ^ (-1 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb]
    norm_num
  calc
    _ = b ^ (-(3 / 2) : ℝ) * ((1 + Real.sqrt b * ℓ) * g) := by rw [← hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (Real.rpow_nonneg hb.le _)

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Quantitative column and first derivative bounds after inverse transport at time zero.
The two slab bounds control the curvature and the `√T`-weighted covariant curvature
gradient. The Yang–Mills equation supplies the time majorant, and Gaussian absorption
turns the remaining displacement term into a factor proportional to the lag. -/
theorem eventually_exists_timeZeroTrace_conjugated_column_bounds_of_skewAction_of_gradient_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hskew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
        IsCovHeatKernelCurv S act T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 → ∀ {Υ Φ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ t ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B t) (fun z => curvature S (B t) z 0 1) x‖ ≤ Υ) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖curvature S (B t) x 0 1‖ ≤ Φ) →
        ∃ K : ℝ → Torus2 → Torus2 → OneFormVal E →L[ℝ] OneFormVal E,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (b / 2) ×ˢ univ) ∧
          (∀ r ∈ Ioc 0 (b / 2), ∀ y x, K r y x = q r y b x) ∧
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x))) ∧
          ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) →
          ∀ (j i : Fin 2) (v : OneFormVal E),
          let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
          let P (w : Fin 2 → ℝ) :=
            transportAlongRay act hskew hB.1.continuousOn y b w 1
          let x := torusProj (y + δ)
          let Λ := ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
            (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1)
          let g := Real.exp (-(c * dist x (torusProj y) ^ 2 / b))
          let L := ‖act.toContinuousBilinearMap‖
          ENNReal.ofReal ‖(P δ).adjoint (K 0 (torusProj y) x v i)‖ ≤
            Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * g) * ENNReal.ofReal ‖v‖ ∧
          ∃ D : E, HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint
              (K 0 (torusProj y) (torusProj (y + δ + u • Pi.single j 1)) v i)) D 0 ∧
            ENNReal.ofReal ‖D‖ ≤
              Λ * ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) *
                ((1 + L * (b * Υ + (3 + 2 / c) * b * Φ)) * g)) * ENNReal.ofReal ‖v‖ := by
  filter_upwards [eventually_exists_timeZeroTrace_conjugated_column_bounds_of_skewAction
    S act hLie hskew] with C₀ hC₀
  obtain ⟨c, C, hc, hC, hk⟩ := hC₀
  refine ⟨c / 2, C, half_pos hc, hC, ?_⟩
  intro T B hB q hq b hb hb₁ Υ Φ hΥ hΦ hgrad hcurv
  obtain ⟨K, hK, hKq, hKt, hcol⟩ := hk hB hq b hb hb₁
  refine ⟨K, hK, hKq, hKt, ?_⟩
  intro y δ hδ j i v _ P x Λ g L
  have hT : 0 < T := hb.1.trans_le hb.2
  let a : ℝ := Υ / Real.sqrt T
  have ha : ∀ t ∈ Ioo 0 b, ∀ x, ‖deriv (fun r => B r x) t j‖ ≤ a := by
    intro t ht z
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le hb.2⟩
    have htI : t ∈ interior (Icc 0 T) := by simpa only [interior_Icc] using htT
    refine (norm_deriv_le_covariantGradient_curvature01_of_isYMFlowOn S hB htI z j).trans ?_
    exact (le_div_iff₀ (Real.sqrt_pos.2 hT)).2 (by
      simpa only [mul_comm] using hgrad t htT z)
  have hf : ∀ t ∈ Ioo 0 b, ∀ z l, ‖curvature S (B t) z l j‖ ≤ Φ := by
    intro t ht z l
    exact (norm_curvature_component_le_curvature01 S (B t) z l j).trans
      (hcurv t ⟨ht.1, ht.2.trans_le hb.2⟩ z)
  obtain ⟨h₀, D, hD, h₁⟩ := hcol y hδ j i v (a := fun _ => a) (f := fun _ => Φ)
    (fun _ _ => div_nonneg hΥ (Real.sqrt_nonneg _)) (fun _ _ => hΦ)
    intervalIntegrable_const intervalIntegrable_const intervalIntegrable_const ha hf
  have hg : Real.exp (-(c * dist x (torusProj y) ^ 2 / b)) ≤ g := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hb.1.le)
  have h₀prof : b ^ (-1 : ℝ) * Real.exp (-(c * dist x (torusProj y) ^ 2 / b)) ≤
      b ^ (-1 : ℝ) * g := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hb.1.le _)
  refine ⟨h₀.trans (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h₀prof)) le_rfl),
    D, hD, h₁.trans ?_⟩
  let d := ∑ l : Fin 2, |δ l|
  let r := dist x (torusProj y)
  let ℓ := L * ((∫ _ in (0 : ℝ)..b, a) +
    (d / Real.sqrt (3 * b)) * Real.sqrt (∫ _ in (0 : ℝ)..b, Φ ^ 2))
  let G := Real.exp (-(c * r ^ 2 / b))
  have hd : d ≤ 2 * r := by
    rw [show r = ‖δ‖ from dist_torusProj_add_eq_norm_of_abs_lt_pi y δ hδ]
    simp only [d, Fin.sum_univ_two, ← Real.norm_eq_abs]
    exact (add_le_add (norm_le_pi_norm δ 0) (norm_le_pi_norm δ 1)).trans_eq (by ring)
  have hℓ : 0 ≤ ℓ := by
    simp only [ℓ, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hd₀ : 0 ≤ d := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have ha₀ : 0 ≤ a := div_nonneg hΥ (Real.sqrt_nonneg _)
    have hb₀ : 0 ≤ b := hb.1.le
    have hL : 0 ≤ L := norm_nonneg act.toContinuousBilinearMap
    positivity
  have hscaled : Real.sqrt b * ℓ ≤ L * (b * Υ + Real.sqrt b * d * Φ / Real.sqrt 3) := calc
    _ = L * (Real.sqrt b * ((∫ _ in (0 : ℝ)..b, a) +
        (d / Real.sqrt (3 * b)) * Real.sqrt (∫ _ in (0 : ℝ)..b, Φ ^ 2))) := by
      dsimp only [ℓ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sqrt_mul_const_ray_majorant_le hb.1 hb.2 hΥ hΦ) (norm_nonneg act.toContinuousBilinearMap)
  have hprof := normalized_ray_deriv_profile_le hb.1 hb₁ hc (dist_nonneg (x := x)) hd
    (show 0 ≤ L from norm_nonneg act.toContinuousBilinearMap) hΥ hΦ hscaled
  have hprof' : ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) * G) +
      ENNReal.ofReal ℓ * ENNReal.ofReal (b ^ (-1 : ℝ) * G) ≤
        ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) *
          ((1 + L * (b * Υ + (3 + 2 / (c / 2)) * b * Φ)) * g)) := by
    have hG : 0 ≤ G := Real.exp_nonneg _
    rw [← ENNReal.ofReal_mul hℓ,
      ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hb.1.le _) hG)
        (mul_nonneg hℓ (mul_nonneg (Real.rpow_nonneg hb.1.le _) hG))]
    exact ENNReal.ofReal_le_ofReal hprof
  exact mul_le_mul' (mul_le_mul' le_rfl hprof') le_rfl

end SkewAction

theorem eventually_exists_timeZeroTrace_conjugated_column_bounds_of_gradient_le
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 → ∀ {Υ Φ : ℝ}, 0 ≤ Υ → 0 ≤ Φ →
        (∀ t ∈ Ioo 0 T, ∀ x, Real.sqrt T *
          ‖covariantGradient S.bracket (B t) (fun z => curvature S (B t) z 0 1) x‖ ≤ Υ) →
        (∀ t ∈ Ioo 0 T, ∀ x, ‖curvature S (B t) x 0 1‖ ≤ Φ) →
        ∃ K : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (b / 2) ×ˢ univ) ∧
          (∀ r ∈ Ioc 0 (b / 2), ∀ y x, K r y x = q r y b x) ∧
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x))) ∧
          ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) →
          ∀ (j i : Fin 2) (v : OneFormVal 𝔤),
          let _ : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
          let P (w : Fin 2 → ℝ) :=
            transportAlongRay S.bracket S.inner_bracket_left hB.1.continuousOn y b w 1
          let x := torusProj (y + δ)
          let Λ := ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
            (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1)
          let g := Real.exp (-(c * dist x (torusProj y) ^ 2 / b))
          let L := ‖S.bracket.toContinuousBilinearMap‖
          ENNReal.ofReal ‖(P δ).adjoint (K 0 (torusProj y) x v i)‖ ≤
            Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * g) * ENNReal.ofReal ‖v‖ ∧
          ∃ D : 𝔤, HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint
              (K 0 (torusProj y) (torusProj (y + δ + u • Pi.single j 1)) v i)) D 0 ∧
            ENNReal.ofReal ‖D‖ ≤
              Λ * ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) *
                ((1 + L * (b * Υ + (3 + 2 / c) * b * Φ)) * g)) * ENNReal.ofReal ‖v‖ := by
  exact eventually_exists_timeZeroTrace_conjugated_column_bounds_of_skewAction_of_gradient_le
    S S.bracket S.bracket_act S.inner_bracket_left

end YangMillsGlobal.Proofs

end
