/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.RoughStartScalarLp
public import YangMillsGlobal.Heat.RoughStartScalarRestart
public import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

/-! # Spatial smoothing for rough-start scalar propagation (F-7a, spatial part)

Half-time restart and the `L^r → L^∞` estimate at `t/2` give
`√t^k ‖D^w v(t,x)‖ ≲ t^{-1/r} ‖f‖_{L^r} (1 + curvNorm_{k-1}^k)` in `ENNReal`. -/

public section

open Filter MeasureTheory Set

namespace YangMillsGlobal

/-- `(t/2)^(-a) ≤ 2 t^(-a)` for `a ≤ 1`. -/
private theorem rpow_neg_half_le_two_mul {t a : ℝ} (ht : 0 < t) (ha : a ≤ 1) :
    (t / 2) ^ (-a) ≤ 2 * t ^ (-a) := by
  have h2 : (2 : ℝ) ^ a ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ha
  have hpos : 0 < t ^ (-a) := Real.rpow_pos_of_pos ht _
  rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left h2 hpos.le

section Spatial

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (F-7a, spatial words): for `0 < t ≤ min T 2`,
`√t^k ‖D^w v(t,x)‖ ≤ C t^{-1/r} ‖f‖_{L^r} (1 + curvNorm_{t/2,t,k-1}^k)` in `ENNReal`,
with `C` independent of `r ≥ 1`. -/
theorem exists_ofReal_norm_covariantDerivativeWord_isCovHeatPropagation_le_rpow
    (S : YMHSetting n 𝔤 V) (k : ℕ)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ {f : Torus2 → V}, MemLp f (ENNReal.ofReal r) →
      ∀ {v₀ : TestDual V}, IsRepresentedBy v₀ f →
      ∀ {v : ℝ → Torus2 → V},
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
        ∀ {t : ℝ}, t ∈ Ioc 0 T → t ≤ 2 → ∀ w : List (Fin 2), w.length = k → ∀ x : Torus2,
          ENNReal.ofReal (Real.sqrt t ^ k * ‖covariantDerivativeWord
              ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x‖) ≤
            ENNReal.ofReal (C * t ^ (-(1 / r)) * (∫ y, ‖f y‖ ^ r) ^ (1 / r)) *
              (1 + curvNorm S B (fun r => curvature S (B r)) (t / 2) t (k - 1) ^ k) := by
  obtain ⟨C₁, hC₁, hL⟩ :=
    exists_norm_le_rpow_of_isCovHeatPropagation_of_integrable S hκ hκ' hT hB hDF
  obtain ⟨C₂, hC₂, hE⟩ := exists_norm_covariantDerivativeWord_isCovHeatPropagation_le_half
    (n := n) (𝔤 := 𝔤) (V := V) k
  let act : 𝔤 →ₗ[ℝ] V →ₗ[ℝ] V := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let c : ℝ := 4 * ‖act.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by positivity
  let lossFactor : ℝ := max 1 (c ^ k)
  have hlossFactor : 0 < lossFactor := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  refine ⟨2 * C₂ * lossFactor * C₁, by positivity, ?_⟩
  intro r hr f hf v₀ hrep v hv t ht ht₂ w hw x
  have hr0 : 0 < r := by linarith
  have ha : 1 / r ≤ 1 := (div_le_one hr0).2 hr
  have hhalf : t / 2 ∈ Ioc 0 T := ⟨half_pos ht.1, (half_lt_self ht.1).le.trans ht.2⟩
  let I : ℝ := (∫ y, ‖f y‖ ^ r) ^ (1 / r)
  have hI0 : 0 ≤ I := Real.rpow_nonneg (integral_nonneg fun y => by positivity) _
  let Q := curvNorm S B (fun r => curvature S (B r)) (t / 2) t (k - 1)
  let N := scalarTerminalWordCurvatureControl S act B (t / 2) t k
  have hN : 0 ≤ N :=
    (Proofs.exists_terminal_window_scalarWordCurvatureRate_le S act hB (half_pos ht.1)
      (half_lt_self ht.1) ht.2 k).1
  -- sup bound at `t/2`
  have hsup : (⨆ y : Torus2, ‖v (t / 2) y‖) ≤ C₁ * (t / 2) ^ (-(1 / r)) * I :=
    ciSup_le fun y => hL hr hf hrep hv hhalf (by linarith) y
  have hM2 : C₁ * (t / 2) ^ (-(1 / r)) * I ≤ 2 * (C₁ * t ^ (-(1 / r)) * I) := by
    calc
      _ ≤ C₁ * (2 * t ^ (-(1 / r))) * I :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rpow_neg_half_le_two_mul ht.1 ha) hC₁0.le) hI0
      _ = _ := by ring
  have hReal : Real.sqrt t ^ k * ‖covariantDerivativeWord act (B t) (v t) w x‖ ≤
      C₂ * (1 + N ^ k) * (C₁ * (t / 2) ^ (-(1 / r)) * I) :=
    (hE S hB hv t ht ht₂ w hw x).trans
      (mul_le_mul_of_nonneg_left hsup
        (mul_nonneg hC₂.le (add_nonneg zero_le_one (pow_nonneg hN k))))
  have hControl : ENNReal.ofReal N ≤ ENNReal.ofReal c * Q :=
    ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn S act hB
      (half_pos ht.1) (half_lt_self ht.1) ht.2 k
  have hOne : (1 : ENNReal) ≤ ENNReal.ofReal lossFactor := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_max_left 1 (c ^ k))
  have hPow : ENNReal.ofReal N ^ k ≤ ENNReal.ofReal lossFactor * Q ^ k := by
    calc
      _ ≤ (ENNReal.ofReal c * Q) ^ k := pow_le_pow_left' hControl k
      _ = ENNReal.ofReal (c ^ k) * Q ^ k := by rw [mul_pow, ENNReal.ofReal_pow hc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (le_max_right 1 (c ^ k))) zero_le
  have hGain : 1 + ENNReal.ofReal N ^ k ≤ ENNReal.ofReal lossFactor * (1 + Q ^ k) := by
    rw [mul_add, mul_one]
    exact add_le_add hOne hPow
  have hMenn : ENNReal.ofReal (C₁ * (t / 2) ^ (-(1 / r)) * I) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (C₁ * t ^ (-(1 / r)) * I) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hM2
  have hCoef : 0 ≤ C₂ * (1 + N ^ k) :=
    mul_nonneg hC₂.le (add_nonneg zero_le_one (pow_nonneg hN k))
  calc
    ENNReal.ofReal (Real.sqrt t ^ k * ‖covariantDerivativeWord act (B t) (v t) w x‖)
        ≤ ENNReal.ofReal (C₂ * (1 + N ^ k) * (C₁ * (t / 2) ^ (-(1 / r)) * I)) :=
      ENNReal.ofReal_le_ofReal hReal
    _ = ENNReal.ofReal C₂ * (1 + ENNReal.ofReal N ^ k) *
          ENNReal.ofReal (C₁ * (t / 2) ^ (-(1 / r)) * I) := by
      rw [ENNReal.ofReal_mul hCoef, ENNReal.ofReal_mul hC₂.le,
        ENNReal.ofReal_add zero_le_one (pow_nonneg hN _), ENNReal.ofReal_one,
        ENNReal.ofReal_pow hN]
    _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal lossFactor * (1 + Q ^ k)) *
          (ENNReal.ofReal 2 * ENNReal.ofReal (C₁ * t ^ (-(1 / r)) * I)) := by
      gcongr
    _ = ENNReal.ofReal ((2 * C₂ * lossFactor) * (C₁ * t ^ (-(1 / r)) * I)) *
          (1 + Q ^ k) := by
      have hScale : 0 ≤ 2 * C₂ * lossFactor := by positivity
      have hTwoC₂ : 0 ≤ 2 * C₂ := by positivity
      rw [ENNReal.ofReal_mul hScale, ENNReal.ofReal_mul hTwoC₂,
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
      ac_rfl
    _ = _ := by congr 2; ring

end Spatial

end YangMillsGlobal

end
