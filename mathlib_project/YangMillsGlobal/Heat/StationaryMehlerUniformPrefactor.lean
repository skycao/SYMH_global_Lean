/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerQuantitativeMajorants

import Mathlib.MeasureTheory.Measure.Real
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison

import YangMillsGlobal.Prelim.CovariantCommutators

/-! # The uniform curvature prefactor for the Mehler comparison -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem lintegral_Ioc_le_of_bound_Ioo {f : ℝ → ℝ≥0∞} {T m : ℝ} (hm : 0 ≤ m)
    (hf : ∀ t ∈ Ioo 0 T, f t ≤ ENNReal.ofReal m) :
    (∫⁻ t in Ioc 0 T, f t) ≤ ENNReal.ofReal (T * m) := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  calc
    _ ≤ ∫⁻ _ in Ioo 0 T, ENNReal.ofReal m := setLIntegral_mono' measurableSet_Ioo hf
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, ← ENNReal.ofReal_mul' hm]

private theorem curvatureWordSlabNorm_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (w : List (Fin 2)) {T c m : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (h : ∀ t ∈ Ioo 0 T, ∀ x,
      ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) w x‖ ≤ m) :
    let F := fun t => curvature S (B t)
    ((∫⁻ t in Ioc 0 T, weightedTwoFormSup S B F w (c + 1 / 2) 0 t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
      ∫⁻ t in Ioc 0 T, weightedTwoFormSup S B F w c 0 t) ≤
      ENNReal.ofReal (2 * (T ^ (c + 1) * m)) := by
  intro F
  have hPow (a : ℝ) (ha : 0 ≤ a) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      weightedTwoFormSup S B F w a 0 t ≤ ENNReal.ofReal (T ^ a * m) := by
    rw [weightedTwoFormSup, sub_zero, ENNReal.ofReal_mul (Real.rpow_nonneg hT.le a)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1.le ht.2.le ha)) ?_
    exact iSup_le fun x => ENNReal.ofReal_le_ofReal (by
      simpa only [F, twoFormNorm_twoFormDerivativeWord_curvature] using h t ht x)
  have hL1 : (∫⁻ t in Ioc 0 T, weightedTwoFormSup S B F w c 0 t) ≤
      ENNReal.ofReal (T ^ (c + 1) * m) := by
    refine (lintegral_Ioc_le_of_bound_Ioo
      (mul_nonneg (Real.rpow_nonneg hT.le c) hm) (fun t ht => hPow c hc t ht)).trans_eq ?_
    congr 1
    calc
      T * (T ^ c * m) = (T ^ c * T ^ (1 : ℝ)) * m := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hT]
  let K := T ^ (c + 1 / 2) * m
  have hK : 0 ≤ K := mul_nonneg (Real.rpow_nonneg hT.le _) hm
  have hSq : (∫⁻ t in Ioc 0 T, weightedTwoFormSup S B F w (c + 1 / 2) 0 t ^ (2 : ℝ)) ≤
      ENNReal.ofReal (T * K ^ 2) := by
    apply lintegral_Ioc_le_of_bound_Ioo (sq_nonneg K)
    intro t ht
    rw [ENNReal.ofReal_pow hK, ← ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow (hPow _ (by positivity) t ht) (by norm_num)
  have hRoot : ENNReal.ofReal (T * K ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (T ^ (c + 1) * m) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hT.le, Real.sqrt_sq hK, Real.sqrt_eq_rpow]
    congr 1
    dsimp only [K]
    rw [← mul_assoc, ← Real.rpow_add hT]
    congr 2
    ring
  exact (add_le_add ((ENNReal.rpow_le_rpow hSq (by norm_num)).trans_eq hRoot) hL1).trans_eq
    (by rw [← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat])

/-- The frozen curvature norm of order one bounded by the source-scaled suprema
on the same slab (TeX 1476–1486 and 5493–5501). -/
theorem curvNorm_curvature_one_le_of_gradient_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {T Φ Υ : ℝ} (hT : 0 < T) (hΦ : 0 ≤ Φ) (hΥ : 0 ≤ Υ)
    (hcurv : ∀ t ∈ Ioo 0 T, ∀ x, ‖curvature S (B t) x 0 1‖ ≤ Φ)
    (hgrad : ∀ t ∈ Ioo 0 T, ∀ x, Real.sqrt T *
      ‖covariantGradient S.bracket (B t) (fun z => curvature S (B t) z 0 1) x‖ ≤ Υ) :
    curvNorm S B (fun t => curvature S (B t)) 0 T 1 ≤ ENNReal.ofReal (2 * T * Φ + 4 * T * Υ) := by
  have hZero := curvatureWordSlabNorm_le S B [] (c := 0) hT le_rfl hΦ
    (fun t ht x => by simpa only [covariantDerivativeWord] using hcurv t ht x)
  have hOne (j : Fin 2) := curvatureWordSlabNorm_le S B [j] (c := 1 / 2) hT
    (by norm_num) (div_nonneg hΥ (Real.sqrt_nonneg T)) (fun t ht x => by
      dsimp only [covariantDerivativeWord]
      refine (PiLp.norm_apply_le
        (covariantGradient S.bracket (B t) (fun z => curvature S (B t) z 0 1) x) j).trans ?_
      exact (le_div_iff₀ (Real.sqrt_pos.2 hT)).2 (by simpa only [mul_comm] using hgrad t ht x))
  have h0 : covariantDerivativeWords 0 = [[]] := rfl
  have h1 : covariantDerivativeWords 1 = [[0], [1]] := rfl
  have hCast1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  have hCast2 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  have h11 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hScale : T ^ ((1 / 2 : ℝ) + 1) * (Υ / Real.sqrt T) = T * Υ := by
    rw [Real.rpow_add hT, ← Real.sqrt_eq_rpow, Real.rpow_one]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hT)]
  simp only [zero_add, Real.rpow_one] at hZero
  simp only [h11, hScale] at hOne
  rw [curvNorm_eq_Ioc, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_zero, zero_add, zero_div, hCast1, hCast2]
  refine (add_le_add hZero (add_le_add (hOne 0) (hOne 1))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The Gaussian prefactor is uniform in the slab when expressed using the
curvature supremum and the source-normalized first curvature derivative (TeX 5972–5977). -/
theorem gronwallFactor_mul_one_add_curvNorm_one_le_of_gradient_le (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {C₀ T Φ Υ : ℝ} (hC₀ : 0 ≤ C₀)
    (hT : 0 < T) (hΦ : 0 ≤ Φ) (hΥ : 0 ≤ Υ)
    (hcurv : ∀ t ∈ Ioo 0 T, ∀ x, ‖curvature S (B t) x 0 1‖ ≤ Φ)
    (hgrad : ∀ t ∈ Ioo 0 T, ∀ x, Real.sqrt T *
      ‖covariantGradient S.bracket (B t) (fun z => curvature S (B t) z 0 1) x‖ ≤ Υ) :
    let F := fun t => curvature S (B t)
    gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 1) ≤
      ENNReal.ofReal (Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ)) := by
  intro F
  have hI : twoFormL1LinfNorm F 0 T ≤ ENNReal.ofReal (T * Φ) := by
    rw [twoFormL1LinfNorm_eq_Ioc]
    refine lintegral_Ioc_le_of_bound_Ioo hΦ fun t ht => iSup_le fun x => ?_
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [F, twoFormNorm_curvature_eq_norm] using hcurv t ht x)
  have hG : gronwallFactor C₀ F 0 T ≤ ENNReal.ofReal (Real.exp (C₀ * T * Φ)) := by
    unfold gronwallFactor
    refine (ennrealExpMul_mono_right hC₀ hI).trans_eq ?_
    rw [ennrealExpMul_of_ne_top C₀ ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hT.le hΦ)]
    congr 2
    ring
  have hNorm := curvNorm_curvature_one_le_of_gradient_le S B hT hΦ hΥ hcurv hgrad
  have hExtra : 1 + 2 * T * Φ + 4 * T * Υ ≤
      Real.exp (2 * T * Φ) * (1 + 4 * T * Υ) := by
    calc
      _ ≤ (1 + 2 * T * Φ) * (1 + 4 * T * Υ) := by
        nlinarith only [mul_nonneg (show 0 ≤ 2 * T * Φ by positivity)
          (show 0 ≤ 4 * T * Υ by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [add_comm 1]; exact Real.add_one_le_exp _)
        (by positivity)
  calc
    _ ≤ ENNReal.ofReal (Real.exp (C₀ * T * Φ)) * (1 + ENNReal.ofReal (2 * T * Φ + 4 * T * Υ)) :=
      mul_le_mul' hG (add_le_add le_rfl hNorm)
    _ ≤ ENNReal.ofReal (Real.exp (C₀ * T * Φ)) *
        ENNReal.ofReal (Real.exp (2 * T * Φ) * (1 + 4 * T * Υ)) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      apply mul_le_mul_right
      exact ENNReal.ofReal_le_ofReal (by linarith only [hExtra])
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]
      congr 3
      ring

section SkewAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual time-zero transported column and its first derivative, with a
prefactor uniform over the background slab and explicit near-Yang–Mills dependence
(TeX 5953–5977). -/
theorem eventually_exists_timeZeroTrace_conjugated_column_bounds_uniform_of_skewAction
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
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
            K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (b / 2) ×ˢ univ) ∧
          (∀ r ∈ Ioc 0 (b / 2), ∀ y x, K r y x = q r y b x) ∧
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x))) ∧
          ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) →
          ∀ (j i : Fin 2) (v : OneFormVal E),
          let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
          let P (w : Fin 2 → ℝ) :=
            transportAlongRay act hskew hB.1.continuousOn y b w 1
          let x := torusProj (y + δ)
          let Λ := ENNReal.ofReal C * ENNReal.ofReal (Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ))
          let g := Real.exp (-(c * dist x (torusProj y) ^ 2 / b))
          let L := ‖act.toContinuousBilinearMap‖
          ENNReal.ofReal ‖(P δ).adjoint (K 0 (torusProj y) x v i)‖ ≤
            Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * g) * ENNReal.ofReal ‖v‖ ∧
          ∃ D : E, HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint
              (K 0 (torusProj y) (torusProj (y + δ + u • Pi.single j 1)) v i)) D 0 ∧
            ENNReal.ofReal ‖D‖ ≤ Λ * ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) *
              ((1 + L * (b * Υ + (3 + 2 / c) * b * Φ)) * g)) * ENNReal.ofReal ‖v‖ := by
  filter_upwards [
    eventually_exists_timeZeroTrace_conjugated_column_bounds_of_skewAction_of_gradient_le
      S act hLie hskew,
    eventually_ge_atTop (0 : ℝ)] with C₀ h hC₀
  obtain ⟨c, C, hc, hC, h⟩ := h
  refine ⟨c, C, hc, hC, ?_⟩
  intro T B hB q hq b hb hb₁ Υ Φ hΥ hΦ hgrad hcurv
  obtain ⟨K, hK, hKq, hKt, hCol⟩ := h hB hq b hb hb₁ hΥ hΦ hgrad hcurv
  refine ⟨K, hK, hKq, hKt, ?_⟩
  intro y δ hδ j i v _ P x Λ g L
  obtain ⟨hValue, D, hD, hDeriv⟩ := hCol y hδ j i v
  have hPref : ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
      (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1) ≤ Λ := by
    rw [mul_assoc]
    exact mul_le_mul_right (gronwallFactor_mul_one_add_curvNorm_one_le_of_gradient_le S B
      hC₀ (hb.1.trans_le hb.2) hΦ hΥ hcurv hgrad) _
  exact ⟨hValue.trans (mul_le_mul_left (mul_le_mul_left hPref _) _), D, hD,
    hDeriv.trans (mul_le_mul_left (mul_le_mul_left hPref _) _)⟩

end SkewAction

/-- The uniform bound specialized to the adjoint action. -/
theorem eventually_exists_timeZeroTrace_conjugated_column_bounds_uniform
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
          ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
            K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (b / 2) ×ˢ univ) ∧
          (∀ r ∈ Ioc 0 (b / 2), ∀ y x, K r y x = q r y b x) ∧
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x))) ∧
          ∀ (y : Fin 2 → ℝ) {δ : Fin 2 → ℝ}, (∀ l, |δ l| < Real.pi) →
          ∀ (j i : Fin 2) (v : OneFormVal 𝔤),
          let _ : CompleteSpace 𝔤 := FiniteDimensional.complete ℝ 𝔤
          let P (w : Fin 2 → ℝ) :=
            transportAlongRay S.bracket S.inner_bracket_left hB.1.continuousOn y b w 1
          let x := torusProj (y + δ)
          let Λ := ENNReal.ofReal C * ENNReal.ofReal (Real.exp ((C₀ + 2) * T * Φ) * (1 + 4 * T * Υ))
          let g := Real.exp (-(c * dist x (torusProj y) ^ 2 / b))
          let L := ‖S.bracket.toContinuousBilinearMap‖
          ENNReal.ofReal ‖(P δ).adjoint (K 0 (torusProj y) x v i)‖ ≤
            Λ * ENNReal.ofReal (b ^ (-1 : ℝ) * g) * ENNReal.ofReal ‖v‖ ∧
          ∃ D : 𝔤, HasDerivAt (fun u : ℝ => (P (δ + u • Pi.single j 1)).adjoint
              (K 0 (torusProj y) (torusProj (y + δ + u • Pi.single j 1)) v i)) D 0 ∧
            ENNReal.ofReal ‖D‖ ≤ Λ * ENNReal.ofReal (b ^ (-(3 / 2) : ℝ) *
              ((1 + L * (b * Υ + (3 + 2 / c) * b * Φ)) * g)) * ENNReal.ofReal ‖v‖ := by
  exact eventually_exists_timeZeroTrace_conjugated_column_bounds_uniform_of_skewAction
    S S.bracket S.bracket_act S.inner_bracket_left

end YangMillsGlobal.Proofs

end
