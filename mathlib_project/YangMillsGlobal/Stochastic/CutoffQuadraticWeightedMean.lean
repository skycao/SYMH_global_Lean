/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module
public import YangMillsGlobal.Stochastic.CutoffDerivativeFirstContractionsTwo

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.ParametrixCurvatureLeadingGradient
import YangMillsGlobal.Heat.ParametrixCurvatureLeadingValue
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.Heat.TransportInverse
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Stochastic.CutoffDerivativeFirstContractionsFour
import YangMillsGlobal.Stochastic.CutoffParaCovariantRows
import YangMillsGlobal.Stochastic.CutoffParaMeanDefectFour
import YangMillsGlobal.Stochastic.CylindricalCutoffComparison
/-! # The weighted value–gradient mean -/
public section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology
namespace YangMillsGlobal.Proofs.CutoffEnhancement
variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

local notation "Y" => NoiseSpace 𝔤 V
local notation "Cell" => (Fin 2 → ℝ)
private noncomputable def strengthenedMass (I : Inputs S χ Ω) (ϰ : ℝ) : ℝ≥0∞ :=
  curvNorm S I.B (fun r x i j =>
    r ^ (-(1 - 2 * kappaOf ϰ) / 2) • curvature S (I.B r) x i j) 0 I.T 1

private noncomputable def curvatureSize (I : Inputs S χ Ω) (ϰ : ℝ) : ℝ≥0∞ :=
  1 + curvNorm S I.B (fun r => curvature S (I.B r)) 0 I.T 100 +
    ENNReal.ofReal (I.T ^ ((1 - 2 * kappaOf ϰ) / 2)) * strengthenedMass I ϰ

private theorem curvatureSize_control (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hI : I.Admissible C₀ ϰ T₀) :
    let P := curvatureSize I ϰ
    let F := fun r => curvature S (I.B r)
    1 ≤ P ∧ P ≠ ⊤ ∧
      ∀ s t : ℝ, 0 ≤ s → t ≤ I.T → ∀ k : ℕ, k ≤ 100 →
        gronwallFactor C₀ F s t * P ^ k ≤ ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) := by
  intro P F
  have hP : 1 ≤ P := le_self_add.trans le_self_add
  have hG : 1 ≤ gronwallFactor C₀ F 0 I.T := one_le_gronwallFactor hC₀ _ _ _
  have hLoss : gronwallFactor C₀ F 0 I.T * P ^ (100 : ℕ) ≤
      ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) := hI.2.2.2.2.2.1
  have hPow : P ≤ P ^ (100 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right' hP (by decide : 1 ≤ (100 : ℕ))
  refine ⟨hP, (hPow.trans ((le_mul_of_one_le_left zero_le hG).trans hLoss)
    |>.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  intro s t hs ht k hk
  exact (mul_le_mul' (gronwallFactor_mono_interval hC₀ F hs ht)
    (pow_le_pow_right' hP hk)).trans hLoss

private theorem strengthenedMass_le (I : Inputs S χ Ω) {ϰ : ℝ} (hT : 0 < I.T) :
    let β := (1 - 2 * kappaOf ϰ) / 2
    strengthenedMass I ϰ ≤ ENNReal.ofReal (I.T ^ (-β)) * curvatureSize I ϰ := by
  intro β
  have hW : ENNReal.ofReal (I.T ^ β) * strengthenedMass I ϰ ≤ curvatureSize I ϰ := le_add_self
  calc
    _ = ENNReal.ofReal (I.T ^ (-β)) *
        (ENNReal.ofReal (I.T ^ β) * strengthenedMass I ϰ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _), ← Real.rpow_add hT,
        neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right hW _

private theorem curvatureSize_local (I : Inputs S χ Ω) (ϰ : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ I.T) :
    1 + curvNorm S I.B (fun r => curvature S (I.B r)) s t 0 ≤ curvatureSize I ϰ := by
  have h := (curvNorm_mono_interval S I.B (fun r => curvature S (I.B r)) hs ht 0).trans
    (curvNorm_mono_k S I.B (fun r => curvature S (I.B r)) 0 I.T (by decide : 0 ≤ 100))
  exact (add_le_add_right h 1).trans le_self_add

private noncomputable def connectionMass (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (s t : ℝ) : ℝ :=
  ∫ r in s..t, ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
private noncomputable def curvatureRMS (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (s t : ℝ) : ℝ :=
  Real.sqrt (∫ r in s..t, (⨆ z : Torus2, ‖curvature S (B r) z 0 1‖) ^ 2)
private theorem connectionMass_nonneg (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ connectionMass S B s t :=
  intervalIntegral.integral_nonneg hst (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)

private theorem ofReal_connectionMass_add_curvatureRMS_le
    (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      (I : Inputs S χ Ω) {C₀ ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ →
      kappaOf ϰ ∈ Icc 0 (1 / 2) → 0 < s → s < t → t ≤ I.T →
      ENNReal.ofReal (connectionMass S I.B s t + curvatureRMS S I.B s t) ≤
        ENNReal.ofReal (C * s ^ (-kappaOf ϰ)) * strengthenedMass I ϰ := by
  obtain ⟨A, hA, hTime⟩ := exists_timeConnection_L1_le_strongerCurvNorm_internal S
  refine ⟨A + 1, by positivity, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hI hκ hs hst ht
  let W := strengthenedMass I ϰ
  let k := kappaOf ϰ
  have hα : 2 * k ∈ Icc 0 1 := ⟨by dsimp [k]; linarith [hκ.1],
    by dsimp [k]; linarith [hκ.2]⟩
  have he : -(2 * k) / 2 = -k := by ring
  have hTime' := hTime hs hst.le ht hα hI.2.2.2.2.1.1.2.1
  rw [he] at hTime'
  have hA' : ENNReal.ofReal (connectionMass S I.B s t) ≤
      ENNReal.ofReal (A * s ^ (-k)) * W :=
    ((ofReal_intervalIntegral_le_lintegral hst.le
      (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)).trans
      (lintegral_mono fun _ => ofReal_iSup_le_iSup_ofReal _)).trans hTime'
  let f (r : ℝ) := (⨆ x : Torus2, ‖curvature S (I.B r) x 0 1‖) ^ 2
  have hf : 0 ≤ ∫ r in s..t, f r :=
    intervalIntegral.integral_nonneg_of_forall hst.le fun _ => sq_nonneg _
  have hF : ENNReal.ofReal (∫ r in s..t, f r) ≤
      ∫⁻ r in Icc s t, (⨆ x : Torus2,
        ENNReal.ofReal (twoFormNorm (curvature S (I.B r) x))) ^ (2 : ℝ) := by
    refine (ofReal_intervalIntegral_le_lintegral hst.le fun _ _ => sq_nonneg _).trans ?_
    refine lintegral_mono fun r => ?_
    dsimp only [f]
    rw [ENNReal.ofReal_pow (Real.iSup_nonneg fun _ => norm_nonneg _), ENNReal.rpow_two]
    exact pow_le_pow_left' (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (I.B r)) 2
  have hL2 := curvature_L2_le_strongerCurvNorm_internal S hs hst.le ht hα I.B
  rw [he] at hL2
  have hF' : ENNReal.ofReal (curvatureRMS S I.B s t) ≤
      ENNReal.ofReal (s ^ (-k)) * W := by
    change ENNReal.ofReal (Real.sqrt (∫ r in s..t, f r)) ≤ _
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hf (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact (ENNReal.rpow_le_rpow hF (by norm_num)).trans hL2
  rw [ENNReal.ofReal_add (connectionMass_nonneg S I.B hst.le)
    (show 0 ≤ curvatureRMS S I.B s t from Real.sqrt_nonneg _)]
  exact (add_le_add hA' hF').trans_eq (by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg hs.le _)]
    congr 2
    ring)

private noncomputable def lagWeight (T κ s τ : ℝ) : ℝ :=
  T ^ (-(1 - 2 * κ) / 2) * s ^ (-κ) * Real.sqrt τ
private noncomputable def shortLagWeight (s τ : ℝ) : ℝ :=
  s⁻¹ * τ + s ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ)

private theorem lagWeight_sq {T κ s τ : ℝ} (hT : 0 < T) (hs : 0 < s) (hτ : 0 < τ) :
    (T⁻¹ * τ) ^ (1 - 2 * κ) * s ^ (-(2 * κ)) * τ ^ (2 * κ) =
      lagWeight T κ s τ ^ 2 := by
  rw [Real.mul_rpow (inv_nonneg.mpr hT.le) hτ.le, Real.inv_rpow hT.le, ← Real.rpow_neg hT.le]
  unfold lagWeight
  rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le, ← Real.rpow_mul_natCast hT.le,
    ← Real.rpow_mul_natCast hs.le]
  have hTexp : -(1 - 2 * κ) / 2 * (2 : ℕ) = -(1 - 2 * κ) := by push_cast; ring
  have hsexp : -κ * (2 : ℕ) = -(2 * κ) := by push_cast; ring
  rw [hTexp, hsexp]
  calc
    _ = T ^ (-(1 - 2 * κ)) * s ^ (-(2 * κ)) * (τ ^ (1 - 2 * κ) * τ ^ (2 * κ)) := by ring
    _ = _ := by rw [← Real.rpow_add hτ, sub_add_cancel, Real.rpow_one]

private noncomputable def parametrixError
    (I : Inputs S χ Ω) (C₀ ϰ s t : ℝ) : ℝ≥0∞ :=
  let F := fun r => curvature S (I.B r)
  let M := (curvatureSize I ϰ).toReal
  let X := lagWeight I.T (kappaOf ϰ) s (t - s)
  let N := M ^ 2 * X ^ 2 + (connectionMass S I.B s t + curvatureRMS S I.B s t) *
    Real.sqrt (t - s)
  gronwallFactor C₀ F s t *
    (ENNReal.ofReal N * (1 + curvNorm S I.B F s t 0) + curvNorm S I.B F s t 1)

private theorem parametrixError_le (S : YMHSetting n 𝔤 V) :
    ∃ C > (0 : ℝ), ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
      (I : Inputs S χ Ω) {C₀ ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ →
      0 ≤ C₀ → T₀ ≤ 1 / 128 → kappaOf ϰ ∈ Icc 0 (1 / 2) → 0 < s → s < t → t ≤ I.T →
      let G := I.T ^ (-deltaLossOf ϰ)
      let X := lagWeight I.T (kappaOf ϰ) s (t - s)
      let Z := G * shortLagWeight s (t - s)
      parametrixError I C₀ ϰ s t ≤ ENNReal.ofReal (C * G * (X ^ 2 + min X Z)) := by
  obtain ⟨A, hA, hLong⟩ := ofReal_connectionMass_add_curvatureRMS_le S
  obtain ⟨D, hD, hShort⟩ := cutoffQuadraticShortSlab_curvNorm_le S
  obtain ⟨B, hB, hShortTime⟩ := cutoffQuadraticShortSlab_timeConnection_and_curvatureL2_le S
  let C := (A + 2) + (B + 1 + D)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hI hC₀ hT₀ hκ hs hst ht G X Z
  let τ := t - s
  let F := fun r => curvature S (I.B r)
  let P := curvatureSize I ϰ
  let W := strengthenedMass I ϰ
  let L := gronwallFactor C₀ F s t
  let U := 1 + curvNorm S I.B F s t 0
  let V := curvNorm S I.B F s t 1
  let M := P.toReal
  let Y₀ := (connectionMass S I.B s t + curvatureRMS S I.B s t) * Real.sqrt τ
  have hτ : 0 < τ := sub_pos.mpr hst
  have hG : 0 ≤ G := Real.rpow_nonneg hI.2.2.1.1.le _
  have hX : 0 ≤ X := by
    dsimp only [X, lagWeight]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hI.2.2.1.1.le _)
      (Real.rpow_nonneg hs.le _)) (Real.sqrt_nonneg _)
  have hZ : 0 ≤ Z := by dsimp only [Z, shortLagWeight]; positivity
  have hY₀ : 0 ≤ Y₀ := mul_nonneg (add_nonneg (connectionMass_nonneg S I.B hst.le)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hα : 2 * kappaOf ϰ ∈ Icc 0 1 :=
    ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  obtain ⟨hP, hPtop, hLoss⟩ := curvatureSize_control I hC₀ hI
  have hU : U ≤ P := curvatureSize_local I ϰ hs.le ht
  have hBudget (k : ℕ) (hk : k ≤ 100) : L * P ^ k ≤ ENNReal.ofReal G :=
    hLoss s t hs.le ht k hk
  have hGron : L ≤ ENNReal.ofReal G := by simpa only [pow_zero, mul_one] using hBudget 0 (by decide)
  have hGr1 : L * P ≤ ENNReal.ofReal G := by
    simpa only [pow_one] using hBudget 1 (by decide)
  have hLU : L * U ≤ ENNReal.ofReal G := (mul_le_mul_right hU _).trans hGr1
  have hM : ENNReal.ofReal M = P := ENNReal.ofReal_toReal hPtop
  have hFirst : L * (ENNReal.ofReal (M ^ 2 * X ^ 2) * U) ≤ ENNReal.ofReal (G * X ^ 2) := by
    rw [ENNReal.ofReal_mul (sq_nonneg M), ENNReal.ofReal_pow ENNReal.toReal_nonneg, hM,
      ENNReal.ofReal_mul hG]
    calc
      _ ≤ L * ((P ^ 2 * ENNReal.ofReal (X ^ 2)) * P) := by gcongr
      _ = (L * P ^ 3) * ENNReal.ofReal (X ^ 2) := by rw [pow_succ' P 2]; ac_rfl
      _ ≤ _ := mul_le_mul_left (hBudget 3 (by decide)) _
  have hW := strengthenedMass_le I (ϰ := ϰ) hI.2.2.1.1
  have hScale (a : ℝ) (ha : 0 ≤ a) :
      ENNReal.ofReal (a * s ^ (-kappaOf ϰ)) * W * ENNReal.ofReal (Real.sqrt τ) ≤
        ENNReal.ofReal (a * X) * P := by
    refine (mul_le_mul' (mul_le_mul_right hW _) le_rfl).trans_eq ?_
    rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul ha]
    dsimp only [X, lagWeight]
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hI.2.2.1.1.le _)
      (Real.rpow_nonneg hs.le _)), ENNReal.ofReal_mul (Real.rpow_nonneg hI.2.2.1.1.le _)]
    simp only [neg_div, τ, P]
    ac_rfl
  have hYLong : ENNReal.ofReal Y₀ ≤ ENNReal.ofReal (A * X) * P := by
    dsimp only [Y₀]
    rw [ENNReal.ofReal_mul (add_nonneg (connectionMass_nonneg S I.B hst.le)
      (show 0 ≤ curvatureRMS S I.B s t from Real.sqrt_nonneg _))]
    exact (mul_le_mul_left (hLong I hI hκ hs hst ht) _).trans (hScale A hA.le)
  have hVLong : V ≤ ENNReal.ofReal (2 * X) * P := by
    refine (curvNorm_one_subslab_le_weighted_sqrtLag S (B := I.B) hs hst ht hα).trans ?_
    rw [show -(2 * kappaOf ϰ) / 2 = -kappaOf ϰ by ring]
    rw [show 2 * Real.sqrt (t - s) * s ^ (-kappaOf ϰ) =
        (2 * s ^ (-kappaOf ϰ)) * Real.sqrt τ by dsimp only [τ]; ring,
      ENNReal.ofReal_mul (by positivity)]
    rw [mul_right_comm]
    exact hScale 2 (by norm_num)
  have hLong₀ : L * (ENNReal.ofReal Y₀ * U + V) ≤ ENNReal.ofReal (G * ((A + 2) * X)) := by
    rw [mul_add L, ENNReal.ofReal_mul hG, add_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), mul_add (ENNReal.ofReal G)]
    apply add_le_add
    · calc
        _ ≤ L * ((ENNReal.ofReal (A * X) * P) * P) := by gcongr
        _ = (L * P ^ 2) * ENNReal.ofReal (A * X) := by rw [pow_two]; ac_rfl
        _ ≤ _ := mul_le_mul_left (hBudget 2 (by decide)) _
    · calc
        _ ≤ L * (ENNReal.ofReal (2 * X) * P) := mul_le_mul_right hVLong _
        _ = (L * P) * ENNReal.ofReal (2 * X) := by ac_rfl
        _ ≤ _ := mul_le_mul_left hGr1 _
  obtain ⟨hAshort, hFshort⟩ := hShortTime I hC₀ hT₀ hI hs hst ht
  have hsqrt : τ * Real.sqrt τ = τ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]
    norm_num
  have hYShort : Y₀ ≤ (B + 1) * Z := by
    calc
      _ ≤ (B * G * s ^ (-(3 / 2 : ℝ)) * τ + G * s⁻¹ * Real.sqrt τ) * Real.sqrt τ :=
        mul_le_mul_of_nonneg_right (add_le_add hAshort hFshort) (Real.sqrt_nonneg _)
      _ = B * (G * (s ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ))) + G * (s⁻¹ * τ) := by
        rw [add_mul, mul_assoc (B * G * s ^ (-(3 / 2 : ℝ))), hsqrt,
          mul_assoc (G * s⁻¹), ← sq, Real.sq_sqrt hτ.le]
        ring
      _ ≤ (B + 1) * (G * (s ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ))) +
          (B + 1) * (G * (s⁻¹ * τ)) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (le_mul_of_one_le_left (by positivity) (by linarith))
      _ = _ := by dsimp only [Z, shortLagWeight, τ]; ring
  have hVShort : V ≤ ENNReal.ofReal (D * Z) := (hShort I hC₀ hT₀ hI hs hst ht).trans_eq
    (by congr 1; dsimp only [Z, shortLagWeight]; ring)
  have hShort₀ : L * (ENNReal.ofReal Y₀ * U + V) ≤ ENNReal.ofReal (G * ((B + 1 + D) * Z)) := by
    rw [mul_add L, ENNReal.ofReal_mul hG, add_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), mul_add (ENNReal.ofReal G)]
    exact add_le_add (calc
      _ ≤ L * (ENNReal.ofReal ((B + 1) * Z) * U) := by gcongr
      _ = (L * U) * ENNReal.ofReal ((B + 1) * Z) := by ac_rfl
      _ ≤ _ := mul_le_mul_left hLU _)
      (mul_le_mul' hGron hVShort)
  have hCombine (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ C) :
      ENNReal.ofReal (G * X ^ 2) + ENNReal.ofReal (G * (a * b)) ≤
        ENNReal.ofReal (C * G * (X ^ 2 + b)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hC : 1 ≤ C := by dsimp only [C]; linarith
    rw [mul_add]
    exact add_le_add (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC)
      (by rw [mul_left_comm G, mul_assoc]; gcongr)
  have hSplit : parametrixError I C₀ ϰ s t =
      L * (ENNReal.ofReal (M ^ 2 * X ^ 2) * U) + L * (ENNReal.ofReal Y₀ * U + V) := by
    change L * (ENNReal.ofReal (M ^ 2 * X ^ 2 + Y₀) * U + V) = _
    rw [ENNReal.ofReal_add (by positivity) hY₀, add_mul, add_assoc, mul_add]
  rw [hSplit]
  rcases le_total X Z with h | h
  · rw [min_eq_left h]
    exact (add_le_add hFirst hLong₀).trans (hCombine _ _ (by positivity) hX (by
      dsimp only [C]; linarith))
  · rw [min_eq_right h]
    exact (add_le_add hFirst hShort₀).trans (hCombine _ _ (by positivity) hZ (by
      dsimp only [C]; linarith))

private theorem weightedMean_bumps :
    ∃ φ ψ : Cell → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ Metric.closedBall 0 (1 / 10) ∧
      (∀ z, ‖z‖ < 1 / 20 → φ z = 1) ∧ (∀ z, |φ z| ≤ 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ tsupport ψ ⊆ {z | ∀ i, |z i| ≤ 1 / 4} ∧
      ∀ᶠ z in 𝓝ˢ (tsupport φ), ψ z = 1 := by
  let b : ContDiffBump (0 : Cell) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩
  let d : ContDiffBump (0 : Cell) := ⟨1 / 5, 1 / 4, by norm_num, by norm_num⟩
  have hb : tsupport (b : Cell → ℝ) ⊆ Metric.closedBall 0 (1 / 10) := by rw [b.tsupport_eq]
  refine ⟨b, d, b.contDiff, hb, fun z hz =>
    b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz.le), fun z =>
    (abs_of_nonneg (b.nonneg' z)).trans_le b.le_one, d.contDiff, ?_, ?_⟩
  · rw [d.tsupport_eq]
    exact fun z hz i => (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)
  · rw [eventually_nhdsSet_iff_forall]
    intro z hz
    have hz' : z ∈ Metric.ball (0 : Cell) (1 / 5) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_closedBall_zero_iff.mp (hb hz)).trans_lt (by norm_num)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with w hw
    exact d.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem weightedMean_yEndSum_sub_smul_le
    (A A' : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (B B' : V →L[ℝ] V) (a : ℝ) :
    ‖yEndSum A B - a • yEndSum A' B'‖ ≤ ‖A - a • A'‖ + ‖B - a • B'‖ := by
  let P := A - a • A'
  let Q := B - a • B'
  have he : yEndSum A B - a • yEndSum A' B' = yEndSum P Q := by
    ext z : 1
    change WithLp.toLp 2 (A z.fst, B z.snd) - a • WithLp.toLp 2 (A' z.fst, B' z.snd) =
      WithLp.toLp 2 (P z.fst, Q z.snd)
    simp only [← WithLp.toLp_smul, ← WithLp.toLp_sub]
    rfl
  rw [he]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun z => ?_)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  change ‖WithLp.toLp 2 (P z.fst, Q z.snd)‖ ^ 2 ≤ _
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  change ‖P z.fst‖ ^ 2 + ‖Q z.snd‖ ^ 2 ≤
    (‖P‖ + ‖Q‖) ^ 2 * ‖z.fst‖ ^ 2 + (‖P‖ + ‖Q‖) ^ 2 * ‖z.snd‖ ^ 2
  rw [← mul_pow, ← mul_pow]
  apply add_le_add
  · exact pow_le_pow_left₀ (norm_nonneg _) ((P.le_opNorm z.fst).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg Q)) (norm_nonneg _))) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) ((Q.le_opNorm z.snd).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg P)) (norm_nonneg _))) 2

private theorem weightedMean_block_isometry
    (R : 𝔤 →L[ℝ] 𝔤) (P : V →L[ℝ] V)
    (hR : ∀ u, ‖R u‖ = ‖u‖) (hP : ∀ u, ‖P u‖ = ‖u‖) :
    ∃ U : Y ≃ₗᵢ[ℝ] Y, U.toContinuousLinearMap = yEndSum (oneFormHeatKernel R) P := by
  let L := yEndSum (oneFormHeatKernel R) P
  have hOne (u : OneFormVal 𝔤) : ‖oneFormHeatKernel R u‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2, oneFormHeatKernel_apply, hR]
  have hL (u : Y) : ‖L u‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖oneFormHeatKernel R u.fst‖ ^ 2 + ‖P u.snd‖ ^ 2 = _
    rw [hOne, hP]
  let U : Y →ₗᵢ[ℝ] Y := ⟨L.toLinearMap, hL⟩
  let U' := LinearIsometryEquiv.ofSurjective U
    (LinearMap.injective_iff_surjective.mp U.injective)
  exact ⟨U', rfl⟩

private theorem weightedMean_gaussian_mono {a b τ : ℝ} (hab : a ≤ b) (hτ : 0 < τ)
    (k : ℕ) (x y : Torus2) : paraGaussian b τ k x y ≤ paraGaussian a τ k x y :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (sq_nonneg _)) hτ.le)))
    (Real.rpow_nonneg hτ.le _)

private theorem weightedMean_gaussian_zero {τ : ℝ} (c : ℝ) (x y : Torus2) :
    Real.exp (-(c * dist x y ^ 2 / τ)) / τ = paraGaussian c τ 0 x y := by
  rw [paraGaussian, Nat.cast_zero, zero_add, show -(2 : ℝ) / 2 = -1 by norm_num,
    Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
private theorem weightedMean_gaussian_one {τ : ℝ} (hτ : 0 < τ) (c : ℝ) (x y : Torus2) :
    Real.exp (-(c * dist x y ^ 2 / τ)) / (τ * Real.sqrt τ) = paraGaussian c τ 1 x y := by
  rw [paraGaussian, Nat.cast_one, Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm,
    show (τ * τ ^ (1 / 2 : ℝ))⁻¹ = τ ^ (-(3 / 2 : ℝ)) by
      nth_rw 1 [← Real.rpow_one τ]
      rw [← Real.rpow_add hτ, ← Real.rpow_neg hτ.le]
      norm_num]
  norm_num
private theorem weightedMean_flat_exponent (τ : ℝ) (x y : Torus2) :
    -‖x - y‖ ^ 2 / (64 * τ) = -((1 / 64 : ℝ) * dist x y ^ 2 / τ) := by
  rw [dist_eq_norm, div_mul_eq_div_div]
  ring
private theorem weightedMean_near_parametrix (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ C > (0 : ℝ),
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, T₀ ≤ 1 / 128 → kappaOf ϰ ∈ Icc 0 (1 / 2) →
          I.Admissible C₀ ϰ T₀ → 0 < s → s < t → t ≤ I.T →
          ∀ (i : Fin 2) (x y : Torus2), dist x y < 1 / 20 →
          let τ := t - s
          let G := I.T ^ (-deltaLossOf ϰ)
          let X := lagWeight I.T (kappaOf ϰ) s τ
          let J := X ^ 2 + min X (G * shortLagWeight s τ)
          let a := torusHeatKernel τ (x - y)
          let b := torusPartial i (torusHeatKernel τ) (x - y)
          ∃ U : Y ≃ₗᵢ[ℝ] Y,
            ‖yKernel I.q I.p s y t x - a • U.toContinuousLinearMap‖ ≤
              C * G * paraGaussian c τ 0 x y * J ∧
            ‖covDTerminalKernel (kernelConnection (yAct S) (I.B t) i) i
              (yKernel I.q I.p s y t) x - b • U.toContinuousLinearMap‖ ≤
              C * G * paraGaussian c τ 1 x y * J := by
  obtain ⟨φ, ψ, hφ, hφs, hNear, hAbs, hψ, hψs, hNest⟩ := weightedMean_bumps
  have hr : 0 < (1 : ℝ) / 20 := by norm_num
  have hπ : (1 / 4 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨c₀, hc₀, hV₀⟩ := exists_eventually_norm_curvatureParametrix_terminalValue_le
    hr hφ hφs hNear hAbs S
  obtain ⟨c₁, hc₁, hV₁⟩ := exists_eventually_norm_curvatureParametrix_terminalGradient_le
    hr hφ hφs hNear hAbs S
  obtain ⟨A, hA, hH₀⟩ := exists_norm_covHeatKernel_sub_localizedRayParametrix_le_strongerCurvNorm
    (E := V) hr hφ hφs hNear hAbs S
  obtain ⟨B, hB, hH₁⟩ := exists_norm_paraTerminalGradient_sub_ray_le S
    (higgsAct S) S.inner_rhoStar_left S.ρStar_act hr hφ hφs hNear hAbs
  obtain ⟨D, hD, hError⟩ := parametrixError_le S
  let c := min c₀ (min c₁ (1 / 64))
  refine ⟨c, lt_min hc₀ (lt_min hc₁ (by norm_num)), ?_⟩
  filter_upwards [hV₀, hV₁, eventually_ge_atTop (0 : ℝ)] with C₀ hV₀ hV₁ hC₀
  obtain ⟨K₀, hK₀, hV₀⟩ := hV₀
  obtain ⟨K₁, hK₁, hV₁⟩ := hV₁
  let A' := A * (1 + ‖(higgsAct S).toContinuousBilinearMap‖) ^ 2
  have hA' : 0 < A' := by dsimp [A']; positivity
  let C := (K₀ + K₁ + A' + B) * D
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hT₀ hκ hI hs hst ht i x y hNearXY τ G X J a b
  obtain ⟨z, rfl⟩ := torusProj_surjective y
  let hFlow := hI.2.2.2.2.1.1.2.1
  let hBc := hFlow.1.continuousOn.mono (prod_mono
    (show Icc s I.T ⊆ Ioc 0 I.T from fun _ hw => ⟨hs.trans_le hw.1, hw.2⟩) Subset.rfl)
  let d := centredCellLift z x - z
  let R := transportAlongRay S.bracket S.inner_bracket_left hBc z τ d 1
  let P := transportAlongRay (higgsAct S) S.inner_rhoStar_left hBc z τ d 1
  let F := fun r => curvature S (I.B r)
  let M := (curvatureSize I ϰ).toReal
  let N := M ^ 2 * X ^ 2 + (connectionMass S I.B s t + curvatureRMS S I.B s t) * Real.sqrt τ
  let K := curvNorm S I.B F s t 0
  let E := parametrixError I C₀ ϰ s t
  let Z := D * G * J
  have hT := hI.2.2.1.1
  have hT₁ : I.T ≤ 1 := hI.2.2.1.2.trans (hT₀.trans (by norm_num))
  have hτ : 0 < τ := sub_pos.mpr hst
  have hα : 2 * kappaOf ϰ ∈ Icc 0 1 :=
    ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  obtain ⟨hSize, hTop, _⟩ := curvatureSize_control I hC₀ hI
  have hM : 1 ≤ M := by simpa only [M, ENNReal.toReal_one] using ENNReal.toReal_mono hTop hSize
  have hMass : (ENNReal.ofReal (I.T ^ ((1 - 2 * kappaOf ϰ) / 2)) *
      strengthenedMass I ϰ) ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hTop]
    exact pow_le_pow_left' le_add_self _
  have hKtop : K ≠ ⊤ :=
    (le_add_self.trans_lt ((curvatureSize_local I ϰ hs.le ht).trans_lt hTop.lt_top)).ne
  have hCost : ENNReal.ofReal N * (1 + K) ≤ E := by
    change ENNReal.ofReal N * (1 + K) ≤ gronwallFactor C₀ F s t * (_ + _)
    exact le_self_add.trans (le_mul_of_one_le_left zero_le (one_le_gronwallFactor hC₀ _ _ _))
  have hCost' : ENNReal.ofReal N ≤ E :=
    (le_mul_of_one_le_right' (le_add_of_nonneg_right (zero_le : 0 ≤ K))).trans hCost
  have hZ : E ≤ ENNReal.ofReal Z := hError I hI hC₀ hT₀ hκ hs hst ht
  have hJ : 0 ≤ J := by
    dsimp only [J, X, lagWeight, shortLagWeight]
    exact add_nonneg (sq_nonneg _) (le_min (by positivity)
      (mul_nonneg (Real.rpow_nonneg hT.le _) (by positivity)))
  have hZ₀ : 0 ≤ Z := by
    dsimp only [Z, G]
    exact mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg hT.le _)) hJ
  have hGauss (c' : ℝ) (j : ℕ) : 0 ≤ paraGaussian c' τ j x (torusProj z) :=
    mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)
  have hN₀ : 0 ≤ N := add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (add_nonneg (connectionMass_nonneg S I.B hst.le)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hNorm {f a c' : ℝ} {j : ℕ} (ha : 0 ≤ a) (hc : c ≤ c') :
      ENNReal.ofReal f ≤ ENNReal.ofReal a * ENNReal.ofReal Z *
        ENNReal.ofReal (paraGaussian c' τ j x (torusProj z)) →
      f ≤ a * Z * paraGaussian c τ j x (torusProj z) := by
    intro he
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg ha hZ₀) (hGauss c j))).mp
    rw [ENNReal.ofReal_mul (mul_nonneg ha hZ₀), ENNReal.ofReal_mul ha]
    exact he.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
      (weightedMean_gaussian_mono hc hτ _ _ _)) _)
  have hκ₀ : φ d = 1 := hNear d (by
    rw [show d = centredCellLift z x - z from rfl, norm_centredCellLift_sub,
      ← dist_eq_norm x (torusProj z)]
    exact hNearXY)
  have hψ₀ : ψ d = 1 := by
    have hd : d ∈ tsupport φ := subset_tsupport _ (Function.mem_support.mpr
      (hκ₀ ▸ one_ne_zero))
    exact (hNest.filter_mono (nhds_le_nhdsSet hd)).self_of_nhds
  have hSq := lagWeight_sq (κ := kappaOf ϰ) hT hs hτ
  obtain ⟨⟨p₀, hp₀⟩, _⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hFlow
  have hq := hI.2.2.2.2.2.2.1
  have hp := hI.2.2.2.2.2.2.2.2
  have hq₀ := hV₀ hs hst ht hT₁ hα (one_le_pow₀ hM) hFlow hMass hp₀ hq z
    hψ hπ hψs hNest x
  have hq₁ := hV₁ hs hst ht hT₁ hα (one_le_pow₀ hM) hFlow hMass hp₀ hq z
    hψ hπ hψs hNest i x
  dsimp only at hq₀ hq₁
  rw [show φ (centredCellLift z x - z) = 1 from hκ₀, mul_one,
    localizedRayTransportOperator, show ψ (centredCellLift z x - z) = 1 from hψ₀,
    one_smul] at hq₀
  rw [show φ (centredCellLift z x - z) = 1 from hκ₀, mul_one,
    localizedRayTransportOperator, show ψ (centredCellLift z x - z) = 1 from hψ₀,
    one_smul] at hq₁
  have hNum : M ^ 2 * (I.T⁻¹ * τ) ^ (1 - 2 * kappaOf ϰ) *
      s ^ (-(2 * kappaOf ϰ)) * τ ^ (2 * kappaOf ϰ) =
        M ^ 2 * X ^ 2 := by rw [mul_assoc (M ^ 2), mul_assoc (M ^ 2), hSq]
  rw [hNum, weightedMean_gaussian_zero] at hq₀
  rw [hNum, weightedMean_gaussian_one hτ] at hq₁
  rw [mul_assoc (ENNReal.ofReal K₀)] at hq₀
  rw [mul_assoc (ENNReal.ofReal K₁)] at hq₁
  have hConn₀ : ‖I.q s (torusProj z) t x - a • oneFormHeatKernel R‖ ≤
      K₀ * Z * paraGaussian c τ 0 x (torusProj z) :=
    hNorm hK₀.le (min_le_left _ _) (hq₀.trans (mul_le_mul' (mul_le_mul_right hZ _) le_rfl))
  have hConn₁ : ‖covDTerminalKernel (kernelConnection (oneFormAct S.bracket) (I.B t) i)
      i (I.q s (torusProj z) t) x - b • oneFormHeatKernel R‖ ≤
      K₁ * Z * paraGaussian c τ 1 x (torusProj z) :=
    hNorm hK₁.le ((min_le_right _ _).trans (min_le_left _ _))
      (hq₁.trans (mul_le_mul' (mul_le_mul_right hZ _) le_rfl))
  have hLie (u v : 𝔤) :
      (higgsAct S).toContinuousBilinearMap (S.bracket.toContinuousBilinearMap u v) =
        ((higgsAct S).toContinuousBilinearMap u).comp ((higgsAct S).toContinuousBilinearMap v) -
          ((higgsAct S).toContinuousBilinearMap v).comp ((higgsAct S).toContinuousBilinearMap u) :=
    ContinuousLinearMap.ext (S.ρStar_act u v)
  have hp₀' := hH₀ (higgsAct S) S.inner_rhoStar_left hLie hs hst ht hT₁
    hα (one_le_pow₀ hM) hFlow hMass hp z hψ hπ hψs hNest x
  have hp₁' := hH₁ hs hst ht hT₁ hα (one_le_pow₀ hM) hFlow hMass hp
    hψ hπ hψs hNest i z x
  dsimp only at hp₀' hp₁'
  simp only [show φ (centredCellLift z x - z) = 1 from hκ₀, mul_one,
    localizedRayTransportOperator, show ψ (centredCellLift z x - z) = 1 from hψ₀,
    one_smul, weightedMean_flat_exponent] at hp₀'
  rw [hNum] at hp₀'
  rw [show φ (centredCellLift z x - z) = 1 from hκ₀, mul_one,
    weightedMean_flat_exponent, hNum] at hp₁'
  have hHiggs₀ : ‖I.p s (torusProj z) t x - a • P‖ ≤
      A' * Z * paraGaussian c τ 0 x (torusProj z) := by
    apply hNorm hA'.le ((min_le_right _ _).trans (min_le_right _ _))
    have h := ENNReal.ofReal_le_ofReal (hp₀'.trans_eq (show
      A' * Real.exp (-((1 / 64 : ℝ) * dist x (torusProj z) ^ 2 / τ)) * (N / τ) =
        A' * N * paraGaussian (1 / 64) τ 0 x (torusProj z) by
          rw [← weightedMean_gaussian_zero]; ring))
    rw [ENNReal.ofReal_mul (mul_nonneg hA'.le hN₀), ENNReal.ofReal_mul hA'.le] at h
    exact h.trans (mul_le_mul' (mul_le_mul_right (hCost'.trans hZ) _) le_rfl)
  have hHiggs₁ : ‖covDTerminalKernel (kernelConnection (higgsAct S) (I.B t) i)
      i (I.p s (torusProj z) t) x - b • P‖ ≤ B * Z * paraGaussian c τ 1 x (torusProj z) := by
    apply hNorm hB.le ((min_le_right _ _).trans (min_le_right _ _))
    have h := ENNReal.ofReal_le_ofReal (hp₁'.trans_eq (show
      B * (1 + K.toReal) * Real.exp (-((1 / 64 : ℝ) * dist x (torusProj z) ^ 2 / τ)) *
        (N / (τ * Real.sqrt τ)) = (B * (N * (1 + K.toReal))) *
        paraGaussian (1 / 64) τ 1 x (torusProj z) by
          rw [← weightedMean_gaussian_one hτ]; ring))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hB.le,
      ENNReal.ofReal_mul hN₀, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal hKtop] at h
    exact h.trans (mul_le_mul' (mul_le_mul_right (hCost.trans hZ) _) le_rfl)
  have hLag : τ ∈ Icc 0 (I.T - s) := ⟨hτ.le, sub_le_sub_right ht _⟩
  have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨U, hU⟩ := weightedMean_block_isometry R P
    (norm_transportAlongRay_apply S.bracket S.inner_bracket_left hBc z d hLag hOne)
    (norm_transportAlongRay_apply (higgsAct S) S.inner_rhoStar_left hBc z d hLag hOne)
  refine ⟨U, ?_, ?_⟩
  · rw [hU]
    change ‖yEndSum (I.q s (torusProj z) t x) (I.p s (torusProj z) t x) -
      a • yEndSum (oneFormHeatKernel R) P‖ ≤ _
    refine (weightedMean_yEndSum_sub_smul_le ..).trans ((add_le_add hConn₀ hHiggs₀).trans ?_)
    dsimp only [C, Z]
    rw [show K₀ * (D * G * J) * paraGaussian c τ 0 x (torusProj z) +
        A' * (D * G * J) * paraGaussian c τ 0 x (torusProj z) =
        ((K₀ + A') * D) * G * paraGaussian c τ 0 x (torusProj z) * J by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hD.le)
        (Real.rpow_nonneg hT.le _)) (hGauss c 0)) hJ
  · rw [hU]
    have hqₛ : ContDiff ℝ 1 (I.q s (torusProj z) t ∘ torusProj) :=
      (hq.1.comp_contDiff (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id))) (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
    have hpₛ : ContDiff ℝ 1 (I.p s (torusProj z) t ∘ torusProj) :=
      (hp.1.comp_contDiff (contDiff_const.prodMk (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id))) (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
    change ‖covDTerminalKernel _ i (fun w => yEndSum (I.q s (torusProj z) t w)
      (I.p s (torusProj z) t w)) x - b • yEndSum (oneFormHeatKernel R) P‖ ≤ _
    rw [para_covDTerminal_yEndSum S _ hqₛ hpₛ]
    refine (weightedMean_yEndSum_sub_smul_le ..).trans ((add_le_add hConn₁ hHiggs₁).trans ?_)
    dsimp only [C, Z]
    rw [show K₁ * (D * G * J) * paraGaussian c τ 1 x (torusProj z) +
        B * (D * G * J) * paraGaussian c τ 1 x (torusProj z) =
        ((K₁ + B) * D) * G * paraGaussian c τ 1 x (torusProj z) * J by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hD.le)
        (Real.rpow_nonneg hT.le _)) (hGauss c 1)) hJ

private theorem weightedMean_gaussian_product {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ)
    (x y : Torus2) :
    paraGaussian c τ 0 x y * paraGaussian c τ 1 x y ≤ paraGaussian c τ 3 x y := by
  unfold paraGaussian
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [mul_mul_mul_comm, ← Real.rpow_add hτ]
  have he : Real.exp (-(c * dist x y ^ 2 / τ)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
  rw [show -1 + -(3 / 2 : ℝ) = -(5 / 2) by norm_num]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_nonneg _) he)
    (Real.rpow_nonneg hτ.le _)

/-- Internal. The trace-zero covariance density has a Gaussian bound retaining
both the weighted long-lag gain and the short-subslab gain of the parametrices. -/
theorem cutoffQuadraticRawTrace_norm_le_weightedLag
    (S : YMHSetting n 𝔤 V) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (hTrace : ∑ i, Q (stdOrthonormalBasis ℝ Y i) (stdOrthonormalBasis ℝ Y i) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ D > (0 : ℝ),
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, T₀ ≤ 1 / 128 → kappaOf ϰ ∈ Icc 0 (1 / 2) →
          I.Admissible C₀ ϰ T₀ → 0 < s → s < t → t ≤ I.T →
          ∀ (i : Fin 2) (x y : Torus2),
            let τ := t - s
            let G := I.T ^ (-deltaLossOf ϰ)
            let X := I.T ^ (-(1 - 2 * kappaOf ϰ) / 2) * s ^ (-kappaOf ϰ) * Real.sqrt τ
            let Z := G * (s⁻¹ * τ + s ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ))
            ‖cutoffQuadraticRawTrace I Q i (t, x) (s, y)‖ ≤ D * G ^ 3 *
              (τ ^ (-(5 / 2 : ℝ)) * Real.exp (-(c * dist x y ^ 2 / τ)) *
                (X ^ 2 + min X Z) + Real.sqrt τ) := by
  obtain ⟨d, hd, hNear⟩ := weightedMean_near_parametrix S
  obtain ⟨e, he, _, hRaw⟩ := exists_paraNoiseRows_le_gaussian S
  obtain ⟨F, hF, hFlat⟩ := exists_abs_paraFlatGradient_le_gaussian S
  obtain ⟨A, hA, hTraceBound⟩ := cutoffQuadraticRawTrace_norm_le_of_traceZero (S := S) Q hTrace
  let c := min d (min e (1 / 64))
  have hc : 0 < c := lt_min hd (lt_min he (by norm_num))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hNear, hRaw, cutoffQuadraticRawTrace_norm_le_offChart S Q hTrace]
    with C₀ hNear hRaw hFar
  obtain ⟨D₀, hD₀, hNear⟩ := hNear
  obtain ⟨D₁, hD₁, hRaw⟩ := hRaw
  obtain ⟨D₂, hD₂, hFar⟩ := hFar
  let B := A * D₀ * (D₁ + F)
  let D := max B D₂
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := hD₂.trans_le (le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hT₀ hκ hI hs hst ht i x y τ G X Z
  let J := X ^ 2 + min X Z
  let g₀ := paraGaussian c τ 0 x y
  let g₁ := paraGaussian c τ 1 x y
  let g₃ := τ ^ (-(5 / 2 : ℝ)) * Real.exp (-(c * dist x y ^ 2 / τ))
  let K := yKernel I.q I.p s y t x
  let L := covDTerminalKernel (kernelConnection (yAct S) (I.B t) i) i
    (yKernel I.q I.p s y t) x
  have hτ : 0 < τ := sub_pos.mpr hst
  have hT₁ : T₀ ≤ 1 := hT₀.trans (by norm_num)
  have hIT₁ : I.T ≤ 1 := hI.2.2.1.2.trans hT₁
  have hτ₁ : τ ≤ 1 := (sub_le_self t hs.le).trans (ht.trans hIT₁)
  have hG : 0 ≤ G := Real.rpow_nonneg hI.2.2.1.1.le _
  have hG₁ : 1 ≤ G := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hI.2.2.1.1 hIT₁
    (neg_nonpos.mpr (by unfold deltaLossOf; positivity))
  have hJ : 0 ≤ J := by
    dsimp only [J, X, Z]
    exact add_nonneg (sq_nonneg _) (le_min (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hI.2.2.1.1.le _) (Real.rpow_nonneg hs.le _))
        (Real.sqrt_nonneg _))
      (mul_nonneg hG (by positivity)))
  have hg₀ : 0 ≤ g₀ := by dsimp only [g₀, paraGaussian]; positivity
  have hg₁ : 0 ≤ g₁ := by dsimp only [g₁, paraGaussian]; positivity
  have hg₃ : 0 ≤ g₃ := by dsimp only [g₃]; positivity
  change ‖cutoffQuadraticRawTrace I Q i (t, x) (s, y)‖ ≤ D * G ^ 3 * (g₃ * J + Real.sqrt τ)
  by_cases hxy : dist x y < 1 / 20
  · obtain ⟨U, hV, hGrad⟩ := hNear I hT₀ hκ hI hs hst ht i x y hxy
    let a := torusHeatKernel τ (x - y)
    let b := torusPartial i (torusHeatKernel τ) (x - y)
    have hK : ‖K‖ ≤ D₁ * G * g₀ :=
      (hRaw I hI hT₁ hκ hs hst ht [] (by simp) x y).2.trans
        (mul_le_mul_of_nonneg_left (weightedMean_gaussian_mono
          ((min_le_right _ _).trans (min_le_left _ _)) hτ 0 x y) (by positivity))
    have hE₀ : ‖K - a • U.toContinuousLinearMap‖ ≤ D₀ * G * g₀ * J :=
      hV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (weightedMean_gaussian_mono (min_le_left _ _) hτ 0 x y) (by positivity)) hJ)
    have hE₁ : ‖L - b • U.toContinuousLinearMap‖ ≤ D₀ * G * g₁ * J :=
      hGrad.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (weightedMean_gaussian_mono (min_le_left _ _) hτ 1 x y) (by positivity)) hJ)
    have hb : |b| ≤ F * G * g₁ := by
      refine (hFlat hτ hτ₁ i x y).trans ?_
      have heq : F * τ ^ (-(3 / 2 : ℝ)) * Real.exp (-(dist x y ^ 2 / (16 * τ))) =
          F * paraGaussian (1 / 16) τ 1 x y := by
        rw [paraGaussian, Nat.cast_one, show -((1 : ℝ) + 2) / 2 = -(3 / 2 : ℝ) by norm_num,
          mul_assoc]
        congr 3
        field_simp
      rw [heq]
      exact mul_le_mul (le_mul_of_one_le_right hF.le hG₁)
        (weightedMean_gaussian_mono
          (((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)) hτ 1 x y)
        (by dsimp only [paraGaussian]; positivity) (by positivity)
    refine (hTraceBound I i (t, x) (s, y) U a b).trans ?_
    calc
      _ ≤ A * ((D₁ * G * g₀) * (D₀ * G * g₁ * J) + (D₀ * G * g₀ * J) * (F * G * g₁)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hK hE₁ (norm_nonneg _) (by positivity))
          (mul_le_mul hE₀ hb (abs_nonneg _) (by positivity))) hA.le
      _ = (B * G ^ 2 * J) * (g₀ * g₁) := by dsimp only [B]; ring
      _ ≤ (B * G ^ 2 * J) * g₃ :=
        mul_le_mul_of_nonneg_left (show g₀ * g₁ ≤ g₃ by
          change paraGaussian c τ 0 x y * paraGaussian c τ 1 x y ≤ g₃
          simpa only [g₃, paraGaussian, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
            show -((3 : ℝ) + 2) / 2 = -(5 / 2 : ℝ) by norm_num] using
              weightedMean_gaussian_product hc.le hτ x y) (by positivity)
      _ = B * G ^ 2 * (g₃ * J) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (le_max_left _ _)
          (pow_le_pow_right₀ hG₁ (by decide)) (by positivity) hD.le)
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity) (by positivity)
  · refine (hFar I hT₁ hκ hI hs hst ht i x y (le_of_not_gt hxy)).trans ?_
    exact mul_le_mul (mul_le_mul (le_max_right _ _)
        (pow_le_pow_right₀ hG₁ (by decide)) (by positivity) hD.le)
      (le_add_of_nonneg_left (mul_nonneg hg₃ hJ)) (Real.sqrt_nonneg _) (by positivity)

private theorem weightedMean_interval_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Measurable f) (hg : IntervalIntegrable g volume a b)
    (h : ∀ u ∈ Ioc a b, 0 ≤ f u ∧ f u ≤ g u) :
    IntervalIntegrable f volume a b ∧ (∫ u in a..b, f u) ≤ ∫ u in a..b, g u := by
  have hg' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg
  have hmem : ∀ᵐ u ∂(volume.restrict (Ioc a b)), u ∈ Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  have hf' : IntegrableOn f (Ioc a b) := hg'.mono' hf.aestronglyMeasurable <|
    hmem.mono fun u hu => by rw [Real.norm_of_nonneg (h u hu).1]; exact (h u hu).2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hf', ?_⟩
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_mono_ae hf' hg' (hmem.mono fun u hu => (h u hu).2)

private theorem weightedMean_pow_at_zero {e t : ℝ} (he : -1 < e) (_ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, u ^ e) = t ^ (e + 1) / (e + 1) := by
  rw [integral_rpow (Or.inl he), Real.zero_rpow (by linarith : e + 1 ≠ 0), sub_zero]

private theorem weightedMean_half_pow {a s t : ℝ} (ht : 0 < t) (hs : t / 2 ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ 2) : s ^ (-a) ≤ 4 * t ^ (-a) := by
  have hh : 0 < t / 2 := by positivity
  calc
    _ ≤ (t / 2) ^ (-a) := Real.rpow_le_rpow_of_nonpos hh hs (neg_nonpos.mpr ha)
    _ = (2 : ℝ) ^ a * t ^ (-a) := by
      rw [div_eq_mul_inv, Real.mul_rpow ht.le (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) ha').trans_eq (by norm_num))
      (Real.rpow_nonneg ht.le _)

private theorem weightedMean_pow_integral_half {a t : ℝ} (ht : 0 < t)
    (_ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    (∫ u in (0 : ℝ)..(t / 2), u ^ (-a)) ≤ 2 * t ^ (1 - a) := by
  rw [weightedMean_pow_at_zero (e := -a) (by linarith) (by positivity),
    show -a + 1 = 1 - a by ring]
  apply (div_le_iff₀ (by linarith : 0 < 1 - a)).2
  refine (Real.rpow_le_rpow (by positivity) (by linarith : t / 2 ≤ t)
    (by linarith : 0 ≤ 1 - a)).trans ?_
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (Real.rpow_nonneg ht.le _) (by linarith)

private theorem weightedMean_reflect_sqrt {a b t : ℝ} (hab : a ≤ b) (hb : b ≤ t) :
    IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ))) volume a b ∧
      (∫ s in a..t, (t - s) ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt (t - a) := by
  refine ⟨?_, ?_⟩
  · simpa only [sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := t - b) (b := t - a)
        (show -1 < -(1 / 2 : ℝ) by norm_num)).symm.comp_sub_left t
  · rw [intervalIntegral.integral_comp_sub_left (f := fun r : ℝ => r ^ (-(1 / 2 : ℝ))), sub_self,
      weightedMean_pow_at_zero (by norm_num) (sub_nonneg.mpr (hab.trans hb)), Real.sqrt_eq_rpow]
    norm_num
    ring

private theorem weightedMean_beta_le {a t : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    let f (s : ℝ) := s ^ (-a) * (t - s) ^ (-(1 / 2 : ℝ))
    IntervalIntegrable f volume 0 t ∧ (∫ s in (0 : ℝ)..t, f s) ≤ 16 * t ^ (1 / 2 - a) := by
  intro f
  have hab : 0 ≤ t / 2 := by positivity
  have hbt : t / 2 ≤ t := by linarith
  have hf : Measurable f :=
    (measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)
  have h₀ (s : ℝ) (hs : s ∈ Ioc 0 (t / 2)) :
      0 ≤ f s ∧ f s ≤ (4 * t ^ (-(1 / 2 : ℝ))) * s ^ (-a) := by
    have hhalf : t / 2 ≤ t - s := by linarith [hs.2]
    exact ⟨mul_nonneg (Real.rpow_nonneg hs.1.le _)
      (Real.rpow_nonneg (by linarith : 0 ≤ t - s) _),
      (mul_le_mul_of_nonneg_left (weightedMean_half_pow ht hhalf (by norm_num) (by norm_num))
        (Real.rpow_nonneg hs.1.le _)).trans_eq (mul_comm _ _)⟩
  have h₁ (s : ℝ) (hs : s ∈ Ioc (t / 2) t) :
      0 ≤ f s ∧ f s ≤ (4 * t ^ (-a)) * (t - s) ^ (-(1 / 2 : ℝ)) := by
    have hs' : 0 ≤ s := hab.trans hs.1.le
    exact ⟨mul_nonneg (Real.rpow_nonneg hs' _) (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _),
      mul_le_mul_of_nonneg_right (weightedMean_half_pow ht hs.1.le ha (by linarith))
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)⟩
  obtain ⟨hi₀, hb₀⟩ := weightedMean_interval_mono hab hf
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -a)).const_mul _) h₀
  obtain ⟨hoi, hos⟩ := weightedMean_reflect_sqrt (a := t / 2) (b := t) (t := t) hbt le_rfl
  obtain ⟨hi₁, hb₁⟩ := weightedMean_interval_mono hbt hf (hoi.const_mul _) h₁
  rw [intervalIntegral.integral_const_mul] at hb₀ hb₁
  rw [hos] at hb₁
  refine ⟨hi₀.trans hi₁, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
  calc
    _ ≤ (4 * t ^ (-(1 / 2 : ℝ))) * (2 * t ^ (1 - a)) +
        (4 * t ^ (-a)) * (2 * t ^ (1 / 2 : ℝ)) := by
      exact add_le_add (hb₀.trans (mul_le_mul_of_nonneg_left
        (weightedMean_pow_integral_half ht ha ha') (by positivity)))
        (hb₁.trans (by rw [Real.sqrt_eq_rpow]; gcongr; linarith))
    _ = _ := by
      calc
        _ = 8 * (t ^ (-(1 / 2 : ℝ)) * t ^ (1 - a)) +
            8 * (t ^ (-a) * t ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add ht, ← Real.rpow_add ht,
            show -(1 / 2 : ℝ) + (1 - a) = 1 / 2 - a by ring,
            show -a + 1 / 2 = 1 / 2 - a by ring]
          ring

private theorem weightedMean_logKernel_le {t κ A G : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1 / 2) (hκ : κ ∈ Icc 0 (1 / 4))
    (hA : 1 ≤ A) (hG : 0 ≤ G) (hGt : G ≤ t⁻¹) :
    let f (s : ℝ) := min (A * s ^ (-κ) * (t - s)⁻¹)
      (G * (s⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) + s ^ (-(3 / 2 : ℝ))))
    IntervalIntegrable f volume 0 t ∧
      (∫ s in (0 : ℝ)..t, f s) ≤ 20 * (A * t ^ (-κ)) * (1 + |Real.log t|) := by
  intro f
  let l := t - t ^ 4
  have htt : t ≤ 1 := ht₁.trans (by norm_num)
  have ht₂ : t ^ 4 ≤ t / 2 := by
    have hx : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht.le htt (by decide)
    nlinarith only [hx, mul_le_mul_of_nonneg_right ht₁ ht.le]
  have hl : t / 2 ≤ l := by dsimp only [l]; linarith
  have hlt : l < t := sub_lt_self _ (pow_pos ht _)
  have hf : Measurable f := by
    dsimp only [f]
    exact ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_const.sub measurable_id).inv)).min (measurable_const.mul
      ((measurable_id.inv.mul ((measurable_const.sub measurable_id).pow_const _)).add
        (measurable_id.pow_const _)))
  have hpos {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : 0 ≤ f s := by
    have hlag : 0 ≤ t - s := sub_nonneg.mpr hst
    dsimp only [f]
    exact le_min (by positivity) (by positivity)
  have hTpow : 1 ≤ t ^ (-κ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht htt (neg_nonpos.mpr hκ.1)
  have hAT : 1 ≤ A * t ^ (-κ) := one_le_mul_of_one_le_of_one_le hA hTpow
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have h0 (s : ℝ) (hs : s ∈ Ioc 0 (t / 2)) :
      0 ≤ f s ∧ f s ≤ (A * (2 * t⁻¹)) * s ^ (-κ) := by
    have hs₀ : s ≤ t := hs.2.trans (by linarith)
    refine ⟨hpos hs.1.le hs₀, (min_le_left _ _).trans ?_⟩
    have hlag : (t - s)⁻¹ ≤ 2 * t⁻¹ := by
      refine (inv_anti₀ (show 0 < t / 2 by positivity) (by linarith [hs.2])).trans_eq ?_
      rw [inv_div, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hlag (mul_nonneg hA₀
      (Real.rpow_nonneg hs.1.le _))).trans_eq (by ring)
  have hm (s : ℝ) (hs : s ∈ Ioc (t / 2) l) :
      0 ≤ f s ∧ f s ≤ (4 * (A * t ^ (-κ))) * (t - s)⁻¹ := by
    have hs₀ : s ≤ t := hs.2.trans hlt.le
    refine ⟨hpos (by linarith [hs.1]) hs₀, (min_le_left _ _).trans ?_⟩
    have h := weightedMean_half_pow ht hs.1.le hκ.1 (hκ.2.trans (by norm_num))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hA₀)
      (inv_nonneg.mpr (sub_nonneg.mpr hs₀))).trans_eq (by ring)
  have h1 (s : ℝ) (hs : s ∈ Ioc l t) :
      0 ≤ f s ∧ f s ≤ 4 * G *
        (t⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) + t ^ (-(3 / 2 : ℝ))) := by
    have hs₀ : t / 2 ≤ s := hl.trans hs.1.le
    refine ⟨hpos (by linarith) hs.2, (min_le_right _ _).trans ?_⟩
    have hI : s⁻¹ ≤ 4 * t⁻¹ := by
      simpa only [Real.rpow_neg_one] using
        weightedMean_half_pow (a := 1) ht hs₀ (by norm_num) (by norm_num)
    have hP := weightedMean_half_pow (a := 3 / 2) ht hs₀ (by norm_num) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hI
      (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)) hP) hG).trans_eq (by ring)
  have hIinv : IntervalIntegrable (fun s => (t - s)⁻¹) volume (t / 2) l := by
    apply ContinuousOn.intervalIntegrable
    refine (continuous_const.sub continuous_id).continuousOn.inv₀ fun s hs => ?_
    rw [uIcc_of_le hl] at hs
    exact (sub_pos.mpr (hs.2.trans_lt hlt)).ne'
  obtain ⟨hi₀, hb₀⟩ := weightedMean_interval_mono (by positivity) hf
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith [hκ.2] : -1 < -κ)).const_mul _) h0
  obtain ⟨him, hbm⟩ := weightedMean_interval_mono hl hf (hIinv.const_mul _) hm
  obtain ⟨hiS, hiSbound⟩ := weightedMean_reflect_sqrt hlt.le (le_rfl (a := t))
  obtain ⟨hi₁, hb₁⟩ := weightedMean_interval_mono hlt.le hf
    (((hiS.const_mul t⁻¹).add intervalIntegrable_const).const_mul _) h1
  rw [intervalIntegral.integral_const_mul] at hb₀ hbm hb₁
  have hB₀ : (∫ s in (0 : ℝ)..(t / 2), f s) ≤ 4 * (A * t ^ (-κ)) := by
    have hPow := weightedMean_pow_integral_half ht hκ.1 (hκ.2.trans (by norm_num))
    refine hb₀.trans ((mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq ?_)
    have he : t⁻¹ * t ^ (1 - κ) = t ^ (-κ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
      congr 1
      ring
    linear_combination (4 * A) * he
  have hLag : t - l = t ^ 4 := by dsimp only [l]; ring
  have hInv : (∫ s in (t / 2)..l, (t - s)⁻¹) ≤ 4 * |Real.log t| := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun r : ℝ => r⁻¹), integral_inv, hLag,
      show t - t / 2 = t / 2 by ring]
    · have hr : 0 < (t / 2) / t ^ 4 := by positivity
      have hr' : (t / 2) / t ^ 4 ≤ (t ^ 4)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (by linarith)
      exact (Real.log_le_log hr hr').trans_eq (by
        rw [Real.log_inv, Real.log_pow, abs_of_nonpos (Real.log_nonpos ht.le htt)]
        norm_num)
    · rw [uIcc_of_le (sub_le_sub_left hl _)]
      exact fun h => (sub_pos.mpr hlt).not_ge h.1
  have hBm : (∫ s in (t / 2)..l, f s) ≤ 16 * (A * t ^ (-κ)) * |Real.log t| :=
    hbm.trans ((mul_le_mul_of_nonneg_left hInv (by positivity)).trans_eq (by ring))
  rw [intervalIntegral.integral_add (hiS.const_mul t⁻¹) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hiSbound, intervalIntegral.integral_const,
    hLag, smul_eq_mul] at hb₁
  have hB₁ : (∫ s in l..t, f s) ≤ 12 := by
    have hroot : Real.sqrt (t ^ 4) = t ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sqrt_sq (sq_nonneg _)]
    rw [hroot] at hb₁
    have hGt' : G * t ≤ 1 := (le_inv_mul_iff₀' ht).mp (by simpa only [mul_one] using hGt)
    have hP : t ^ (-(3 / 2 : ℝ)) * t ^ 4 ≤ t := by
      rw [← Real.rpow_natCast (x := t), ← Real.rpow_add ht]
      nth_rw 2 [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_ge ht htt (by norm_num)
    have he : t⁻¹ * (2 * t ^ 2) = 2 * t := by field_simp
    refine hb₁.trans ?_
    rw [he]
    calc
      _ ≤ (4 * G) * (2 * t + t) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (by simpa only [mul_comm] using hP) _)
          (by positivity)
      _ = 12 * (G * t) := by ring
      _ ≤ _ := by linarith
  refine ⟨(hi₀.trans him).trans hi₁, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi₀.trans him) hi₁,
    ← intervalIntegral.integral_add_adjacent_intervals hi₀ him]
  refine (add_le_add (add_le_add hB₀ hBm) hB₁).trans ?_
  nlinarith only [hAT, mul_nonneg (zero_le_one.trans hAT) (abs_nonneg (Real.log t))]

private noncomputable def timeDensity (T κ G t s : ℝ) : ℝ :=
  T ^ (-(1 - 2 * κ)) * (s ^ (-(2 * κ)) * (t - s) ^ (-(1 / 2 : ℝ))) +
    min (T ^ (-(1 - 2 * κ) / 2) * s ^ (-κ) * (t - s)⁻¹)
      (G * (s⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) + s ^ (-(3 / 2 : ℝ)))) + 1

private theorem timeDensity_measurable (T κ G : ℝ) :
    Measurable (fun p : ℝ × ℝ => timeDensity T κ G p.1 p.2) := by
  unfold timeDensity
  fun_prop

private theorem timeDensity_nonneg {T κ G t s : ℝ} (hT : 0 ≤ T) (hG : 0 ≤ G)
    (hs : 0 ≤ s) (hst : s ≤ t) : 0 ≤ timeDensity T κ G t s := by
  have hτ : 0 ≤ t - s := sub_nonneg.mpr hst
  exact add_nonneg (add_nonneg (by positivity)
    (le_min (by positivity) (by positivity))) zero_le_one

private theorem timeDensity_comparison {T κ G t s : ℝ} (hT : 0 < T)
    (hs : 0 < s) (hst : s < t) :
    let τ := t - s
    let X := lagWeight T κ s τ
    τ ^ (-(3 / 2 : ℝ)) * (X ^ 2 + min X (G * shortLagWeight s τ)) + 1 =
      timeDensity T κ G t s := by
  intro τ X
  have hτ : 0 < τ := sub_pos.mpr hst
  have hv : 0 ≤ τ ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hτ.le _
  have e₁ : τ ^ (-(3 / 2 : ℝ)) * Real.sqrt τ = τ⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ,
      show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, Real.rpow_neg_one]
  have e₂ : τ ^ (-(3 / 2 : ℝ)) * τ = τ ^ (-(1 / 2 : ℝ)) := by
    nth_rw 2 [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]
    norm_num
  have e₃ : τ ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero]
  have e₀ : X ^ 2 = T ^ (-(1 - 2 * κ)) * s ^ (-(2 * κ)) * τ := by
    unfold X lagWeight
    rw [mul_pow, mul_pow, Real.sq_sqrt hτ.le, ← Real.rpow_mul_natCast hT.le,
      ← Real.rpow_mul_natCast hs.le]
    push_cast
    ring_nf
  rw [mul_add, mul_min_of_nonneg _ _ hv, e₀]
  dsimp only [X, lagWeight, shortLagWeight, timeDensity]
  have h₀ : τ ^ (-(3 / 2 : ℝ)) * (T ^ (-(1 - 2 * κ) / 2) * s ^ (-κ) * Real.sqrt τ) =
      T ^ (-(1 - 2 * κ) / 2) * s ^ (-κ) * τ⁻¹ := by
    rw [mul_left_comm, e₁]
  have h₂ : τ ^ (-(3 / 2 : ℝ)) *
      (T ^ (-(1 - 2 * κ)) * s ^ (-(2 * κ)) * τ) =
        T ^ (-(1 - 2 * κ)) * s ^ (-(2 * κ)) * τ ^ (-(1 / 2 : ℝ)) := by
    rw [mul_left_comm, e₂]
  have h₁ : τ ^ (-(3 / 2 : ℝ)) * (G * (s⁻¹ * τ +
      s ^ (-(3 / 2 : ℝ)) * τ ^ (3 / 2 : ℝ))) =
        G * (s⁻¹ * τ ^ (-(1 / 2 : ℝ)) + s ^ (-(3 / 2 : ℝ))) := by
    rw [mul_left_comm, mul_add, mul_left_comm _ s⁻¹, mul_left_comm _ (s ^ _), e₂, e₃, mul_one]
  rw [h₀, h₂, h₁, mul_assoc]

private theorem weightedMean_abs_log_ge_one {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1 / 128) :
    1 ≤ |Real.log t| := by
  rw [abs_of_nonpos (Real.log_nonpos ht.le (ht₁.trans (by norm_num)))]
  apply le_neg.mpr
  apply (Real.log_le_iff_le_exp ht).2
  rw [Real.exp_neg]
  exact ht₁.trans ((by norm_num : (1 : ℝ) / 128 ≤ 3⁻¹).trans
    (inv_anti₀ (Real.exp_pos _) Real.exp_one_lt_three.le))

private theorem timeDensity_integral_le {T κ G t : ℝ} (ht : 0 < t) (htT : t ≤ T)
    (hT : T ≤ 1 / 128) (hκ : κ ∈ Icc 0 (1 / 4)) (hG : 0 ≤ G) (hGt : G ≤ t⁻¹) :
    IntegrableOn (timeDensity T κ G t) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, timeDensity T κ G t s) ≤
        64 * T ^ (-(1 - 2 * κ) / 2) * t ^ (-κ) * |Real.log t| := by
  let β := (1 - 2 * κ) / 2
  let A := T ^ (-(1 - 2 * κ) / 2)
  let L := A * t ^ (-κ)
  have hT₀ : 0 < T := ht.trans_le htT
  have ht₁ : t ≤ 1 := htT.trans (hT.trans (by norm_num))
  have hβ : 0 ≤ β := by dsimp [β]; linarith [hκ.2]
  have hAeq : A = T ^ (-β) := by dsimp only [A, β]; rw [neg_div]
  have hA : 1 ≤ A := hAeq ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT₀
    (hT.trans (by norm_num)) (neg_nonpos.mpr hβ)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hA
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (neg_nonpos.mpr hκ.1))
  obtain ⟨hI₀, hB₀⟩ := weightedMean_beta_le ht (a := 2 * κ)
    (by linarith [hκ.1]) (by linarith [hκ.2])
  obtain ⟨hI₁, hB₁⟩ := weightedMean_logKernel_le ht (htT.trans (hT.trans (by norm_num)))
    hκ hA hG hGt
  let M := T ^ (-(1 - 2 * κ))
  have hM : 0 ≤ M := Real.rpow_nonneg hT₀.le _
  have hI : IntervalIntegrable (timeDensity T κ G t) volume 0 t := by
    convert (((hI₀.const_mul M).add hI₁).add (intervalIntegrable_const (c := (1 : ℝ)))) using 1
    rfl
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).1 hI).mono_set
    Ioo_subset_Ioc_self, ?_⟩
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le ht.le]
  unfold timeDensity
  rw [intervalIntegral.integral_add ((hI₀.const_mul M).add hI₁) intervalIntegrable_const,
    intervalIntegral.integral_add (hI₀.const_mul M) hI₁, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hML : M * t ^ (1 / 2 - 2 * κ) ≤ L := by
    have hE : (1 / 2 : ℝ) - 2 * κ = β + -κ := by dsimp only [β]; ring
    have hE' : -(1 - 2 * κ) = -β + -β := by dsimp only [β]; ring
    dsimp only [M, L]
    rw [hAeq, hE, hE', Real.rpow_add ht, Real.rpow_add hT₀]
    have hpow := Real.rpow_le_rpow ht.le htT hβ
    calc
      _ ≤ (T ^ (-β) * T ^ (-β)) * (T ^ β * t ^ (-κ)) := by gcongr
      _ = T ^ (-β) * t ^ (-κ) := by
        rw [mul_assoc, ← mul_assoc (T ^ (-β)) (T ^ β), ← Real.rpow_add hT₀,
          neg_add_cancel, Real.rpow_zero, one_mul]
  have hlog := weightedMean_abs_log_ge_one ht (htT.trans hT)
  have hMt : M * (16 * t ^ (1 / 2 - 2 * κ)) ≤ 16 * L :=
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hML (by norm_num))
  have hfinal := add_le_add
    (add_le_add ((mul_le_mul_of_nonneg_left hB₀ hM).trans hMt) hB₁) (ht₁.trans hL)
  exact hfinal.trans (by
    have he : 64 * A * t ^ (-κ) = 64 * L := by dsimp only [L]; ring
    change 16 * L + 20 * (A * t ^ (-κ)) * (1 + |Real.log t|) + L ≤
      (64 * A * t ^ (-κ)) * |Real.log t|
    rw [he]
    change 16 * L + 20 * L * (1 + |Real.log t|) + L ≤ 64 * L * |Real.log t|
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    nlinarith only [mul_le_mul_of_nonneg_left hlog hL₀, hL₀])

private theorem weightedMean_gaussian_mass {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (x : Torus2) :
    Integrable (fun y : Torus2 => Real.exp (-(c * dist x y ^ 2 / τ))) ∧
      (∫ y : Torus2, Real.exp (-(c * dist x y ^ 2 / τ))) ≤ (2 * Real.pi / c) * τ := by
  let N := (Real.sqrt τ)⁻¹
  have hN : 0 < N := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  have he (y : Torus2) : c * N ^ 2 * dist x y ^ 2 = c * dist x y ^ 2 / τ := by
    dsimp only [N]
    rw [inv_pow, Real.sq_sqrt hτ.le]
    ring
  obtain ⟨hi, hb, _⟩ := integral_exp_neg_mul_dist_sq_rpow_le hc one_pos hN x
  simp_rw [Real.rpow_one, he] at hi hb
  refine ⟨hi, hb.trans_eq ?_⟩
  dsimp only [N]
  rw [one_mul, inv_pow, Real.sq_sqrt hτ.le]
  field_simp

private theorem weightedMean_raw_aesm (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    AEStronglyMeasurable (cutoffQuadraticRawTrace I Q k (t, x))
      (volume.restrict (Prod.fst ⁻¹' Ioo (0 : ℝ) t)) := by
  let E (m : ℕ) := Prod.fst ⁻¹' Ioo (0 : ℝ) t ∩
    {u : ℝ × Torus2 | 1 / (m + 1 : ℝ) ≤ t - u.1}
  have hUnion : Prod.fst ⁻¹' Ioo (0 : ℝ) t = ⋃ m, E m := by
    ext u
    simp only [mem_iUnion]
    exact ⟨fun h => by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr h.2)
      exact ⟨m, h, hm.le⟩, fun ⟨_, h, _⟩ => h⟩
  rw [hUnion, aestronglyMeasurable_iUnion_iff]
  intro m
  exact ((integrableOn_cutoffQuadraticRawTrace_of_lag_ge
    I hχ hT₀ hκ hκ₁ hI Q k (t, x) ht (show 0 < 1 / (m + 1 : ℝ) by positivity)).mono_set
      (inter_subset_inter_left _ (preimage_mono Ioo_subset_Ioc_self))).aestronglyMeasurable

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem weightedMean_spatial_mass {T κ G t s c D : ℝ}
    (hT : 0 < T) (hG : 0 ≤ G) (hD : 0 ≤ D) (hc : 0 < c)
    (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) (x : Torus2)
    {H : Torus2 → Y}
    (hH : ∀ y : Torus2,
      let τ := t - s
      let X := lagWeight T κ s τ
      ‖H y‖ ≤ D * G ^ 3 *
        (τ ^ (-(5 / 2 : ℝ)) * Real.exp (-(c * dist x y ^ 2 / τ)) *
          (X ^ 2 + min X (G * shortLagWeight s τ)) + Real.sqrt τ)) :
    (∫⁻ y : Torus2, ‖H y‖ₑ) ≤
      ENNReal.ofReal ((2 * Real.pi / c + (volume (univ : Set Torus2)).toReal) * D * G ^ 3) *
        ENNReal.ofReal (timeDensity T κ G t s) := by
  let τ := t - s
  let X := lagWeight T κ s τ
  let J := X ^ 2 + min X (G * shortLagWeight s τ)
  let A := τ ^ (-(5 / 2 : ℝ)) * J
  let V := (volume (univ : Set Torus2)).toReal
  let K := 2 * Real.pi / c
  let f (y : Torus2) := Real.exp (-(c * dist x y ^ 2 / τ))
  let b (y : Torus2) := A * f y + Real.sqrt τ
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτ₁ : τ ≤ 1 := (sub_le_self t hs.le).trans ht
  have hJ : 0 ≤ J := by
    dsimp only [J, X, lagWeight, shortLagWeight]
    exact add_nonneg (sq_nonneg _) (le_min (by positivity)
      (mul_nonneg hG (by positivity)))
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hτ.le _) hJ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨hf, hfb⟩ := weightedMean_gaussian_mass hc hτ x
  have hi : Integrable b := (hf.const_mul A).add (integrable_const _)
  have hNN (y : Torus2) : 0 ≤ b y :=
    add_nonneg (mul_nonneg hA (Real.exp_nonneg _)) (Real.sqrt_nonneg _)
  have he : A * τ = τ ^ (-(3 / 2 : ℝ)) * J := by
    dsimp only [A]
    rw [mul_right_comm]
    nth_rw 2 [← Real.rpow_one τ]
    rw [← Real.rpow_add hτ]
    norm_num
  have hb : (∫ y, b y) ≤ (K + V) * timeDensity T κ G t s := by
    dsimp only [b]
    rw [integral_add (hf.const_mul A) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul]
    calc
      _ ≤ A * (K * τ) + V * 1 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hfb hA)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hτ₁) hV)
      _ = K * (τ ^ (-(3 / 2 : ℝ)) * J) + V := by rw [mul_left_comm A K, he, mul_one]
      _ ≤ _ := by
        rw [← timeDensity_comparison hT hs hst]
        change K * (τ ^ (-(3 / 2 : ℝ)) * J) + V ≤ (K + V) * (τ ^ (-(3 / 2 : ℝ)) * J + 1)
        nlinarith only [hK, mul_nonneg hV (mul_nonneg (Real.rpow_nonneg hτ.le
          (-(3 / 2 : ℝ))) hJ)]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (D * G ^ 3) * ENNReal.ofReal (b y) := by
      apply lintegral_mono
      intro y
      change ‖H y‖ₑ ≤ ENNReal.ofReal (D * G ^ 3) * ENNReal.ofReal (b y)
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((hH y).trans_eq (by dsimp only [b, A, f, J]; ring))
    _ = ENNReal.ofReal (D * G ^ 3) * ENNReal.ofReal (∫ y, b y) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hNN)]
    _ ≤ _ := by
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (add_nonneg hK hV), ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      dsimp only [K, V]
      ring

private noncomputable def molLag (m : ℕ) : ℝ := 2 * (((2 : ℝ) ^ m)⁻¹) ^ 2
private theorem molLag_tendsto : Tendsto molLag atTop (𝓝 0) := by
  unfold molLag
  have h : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (h.pow 2).const_mul 2

private noncomputable def shortSource (m : ℕ) (t : ℝ) : Set ℝ :=
  Ioo 0 t ∩ Ioo (t - molLag m) t
private theorem weightedMean_regulated_bounds (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (hT₀ : T₀ ≤ 1 / 128) (hκ : 0 < kappaOf ϰ)
    (hκ₁ : kappaOf ϰ < 1) (hI : I.Admissible C₀ ϰ T₀)
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (k : Fin 2) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
    let H := cutoffQuadraticRawTrace I Q k (t, x)
    let A := Prod.fst ⁻¹' Ioo (0 : ℝ) t
    IntegrableOn H A → ∀ m : ℕ,
      ‖cutoffQuadraticForcingMean I Q k m t x‖ₑ ≤ ∫⁻ u in A, ‖H u‖ₑ ∧
      ‖cutoffQuadraticForcingMean I Q k m t x - ∫ u in A, H u‖ₑ ≤
        ∫⁻ u in Prod.fst ⁻¹' shortSource m t, ‖H u‖ₑ := by
  intro H A hH m
  let B : Set (ℝ × Torus2) := Prod.fst ⁻¹' shortSource m t
  let a (u : ℝ × Torus2) := rhoEps I.ρ (((2 : ℝ) ^ m)⁻¹) (t - u.1) ^ 2
  have hSub : B ⊆ A := preimage_mono inter_subset_left
  have hBm : MeasurableSet B := (measurableSet_Ioo.inter measurableSet_Ioo).preimage measurable_fst
  obtain ⟨ha, he⟩ :=
    cutoffQuadraticForcingMean_eq_regulatedRawTrace I hχ hT₀ hκ hκ₁ hI Q k m (t, x) ht
  have hAe : A =ᵐ[(volume : Measure (ℝ × Torus2))] Prod.fst ⁻¹' Ioc (0 : ℝ) t :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Torus2))).preimage_ae_eq Ioo_ae_eq_Ioc
  have heq : cutoffQuadraticForcingMean I Q k m t x = ∫ u in A, a u • H u :=
    he.trans (setIntegral_congr_set hAe.symm)
  have hInt : IntegrableOn (fun u => a u • H u) A :=
    ha.mono_set (preimage_mono Ioo_subset_Ioc_self)
  have hMem : ∀ᵐ u ∂volume.restrict A, u ∈ A :=
    ae_restrict_mem (measurableSet_Ioo.preimage measurable_fst)
  have ha₁ (u : ℝ × Torus2) (hu : u ∈ A) : a u ∈ Icc 0 1 := by
    have h := rhoEps_mem_Icc_of_nonneg_lag (ε := ((2 : ℝ) ^ m)⁻¹) hI.2.2.2.1
      (sub_nonneg.mpr hu.2.le)
    exact ⟨sq_nonneg _, pow_le_one₀ h.1 h.2⟩
  rw [heq]
  refine ⟨(enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_), ?_⟩
  · filter_upwards [hMem] with u hu
    simp only [← ofReal_norm, norm_smul, Real.norm_of_nonneg (ha₁ u hu).1]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (ha₁ u hu).2)
  · rw [← integral_sub hInt hH]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hμ : (volume.restrict A).restrict B = volume.restrict B := by
      rw [Measure.restrict_restrict hBm, inter_eq_left.mpr hSub]
    change _ ≤ ∫⁻ u in B, ‖H u‖ₑ
    rw [← hμ, ← lintegral_indicator hBm]
    apply lintegral_mono_ae
    filter_upwards [hMem] with u hu
    change ‖a u • H u - H u‖ₑ ≤ B.indicator (fun u => ‖H u‖ₑ) u
    by_cases hB : u ∈ B
    · have h := ha₁ u hu
      have he' : (a u - 1) • H u = a u • H u - H u := by rw [sub_smul, one_smul]
      rw [indicator_of_mem hB, ← he', ← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩))
    · have hl : molLag m ≤ t - u.1 := by
        by_contra! h
        exact hB ⟨hu, ⟨by linarith, hu.2⟩⟩
      have he' : a u = 1 := by
        dsimp only [a]
        rw [rhoEps_eq_one_of_two_sq_le_lag hI.2.2.2.1 (by positivity) hl, one_pow]
      simp [he', indicator_of_notMem hB]

private theorem weightedMean_log_memLp {T q : ℝ} (hT : T ≤ 1) (hq : 0 < q) :
    MemLp Real.log (ENNReal.ofReal q) (volume.restrict (Ioc 0 T)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) T)
  let d : ℝ := 1 / (2 * q)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdq : -d * q = -(1 / 2 : ℝ) := by dsimp only [d]; field_simp
  refine (integrable_norm_rpow_iff Real.measurable_log.aestronglyMeasurable
    (by simp [hq]) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hq.le]
  have hP : Integrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) μ :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).mono_set
      (Ioc_subset_Ioc_right hT)
  have hm := (Real.measurable_log.norm.pow_const q).aestronglyMeasurable (μ := μ)
  refine (hP.const_mul (d⁻¹ ^ q)).mono' hm ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 T))]
    with t ht
  have ha : ‖Real.log t‖ ≤ t ^ (-d) / d := by
    rw [Real.norm_of_nonpos (Real.log_nonpos ht.1.le (ht.2.trans hT))]
    exact neg_le.mp (by simpa only [neg_div] using Real.neg_rpow_div_le_log ht.1.le hd)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ ≤ (t ^ (-d) / d) ^ q := Real.rpow_le_rpow (norm_nonneg _) ha hq.le
    _ = d⁻¹ ^ q * t ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg ht.1.le _) (inv_nonneg.mpr hd.le),
        ← Real.rpow_mul ht.1.le, hdq, mul_comm]

/-- Internal (#106). The weighted mean has a logarithmic bound and converges to the
unregulated trace in every finite time exponent. Trace cancellation suffices for this estimate. -/
theorem cutoffQuadraticWeightedMean_bound (S : YMHSetting n 𝔤 V) {χ : ℝ → ℝ}
    (hχ : χ ∈ dyadicCutoffClass) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (_hQ : IsYEquivariant S Q)
    (hTrace : ∑ a, Q (stdOrthonormalBasis ℝ Y a) (stdOrthonormalBasis ℝ Y a) = 0) :
    UniformBound S χ (fun I ϰ C =>
      ∀ k : Fin 2,
        let κ := kappaOf ϰ
        let μ := volume.restrict (Ioc (0 : ℝ) I.T)
        let F (m : ℕ) (t : ℝ) (x : Torus2) :=
          t ^ κ • cutoffQuadraticForcingMean I Q k m t x
        let G (t : ℝ) (x : Torus2) :=
          t ^ κ • ∫ u in (Prod.fst ⁻¹' Ioo (0 : ℝ) t : Set (ℝ × Torus2)),
            cutoffQuadraticRawTrace I Q k (t, x) u
        (∀ (m : ℕ) (t : ℝ), t ∈ Ioc 0 I.T → ∀ x : Torus2,
          ‖F m t x‖ ≤ C * (I.T ^ (-deltaLossOf ϰ)) ^ 3 *
            I.T ^ (-(1 - 2 * κ) / 2) * |Real.log t|) ∧
        AEStronglyMeasurable (Function.uncurry G) (μ.prod volume) ∧
        ∀ q : ℝ, 1 ≤ q →
          Tendsto (fun m => eLpNorm (fun t => eLpNorm (F m t - G t) ⊤ volume)
            (ENNReal.ofReal q) μ) atTop (𝓝 0)) := by
  unfold UniformBound
  obtain ⟨c, hc, hRows⟩ := cutoffQuadraticRawTrace_norm_le_weightedLag S Q hTrace
  filter_upwards [hRows] with C₀ hRows
  obtain ⟨D, hD, hRows⟩ := hRows
  let B := (2 * Real.pi / c + (volume (univ : Set Torus2)).toReal) * D
  have hB : 0 < B := by dsimp [B]; positivity
  have hSmall : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ ∈ Ioo 0 (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with ϰ hϰ hϰ'
    exact ⟨hϰ, hϰ'⟩
  filter_upwards [hSmall] with ϰ hϰ
  refine ⟨1 / 128, by norm_num, 64 * B, by positivity, ?_⟩
  intro Ω _ I hI k κ μ F G
  let Γ := I.T ^ (-deltaLossOf ϰ)
  let U := B * Γ ^ 3
  let V := (64 * B) * Γ ^ 3 * I.T ^ (-(1 - 2 * κ) / 2)
  let f (t s : ℝ) := ENNReal.ofReal (timeDensity I.T κ Γ t s)
  let h (t x) := cutoffQuadraticRawTrace I Q k (t, x)
  have hκ : 0 < κ := pow_pos hϰ.1 _
  have hκ' : κ ≤ 1 / 4 :=
    (pow_le_pow_left₀ hϰ.1.le hϰ.2.le _).trans (by norm_num [kappaOf])
  have hκ₁ : κ < 1 := hκ'.trans_lt (by norm_num)
  have hIT := hI.2.2.1.1
  have hIT' := hI.2.2.1.2
  have hIT₁ : I.T ≤ 1 := hIT'.trans (by norm_num)
  have hΓ : 0 ≤ Γ := Real.rpow_nonneg hIT.le _
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hδ : deltaLossOf ϰ ≤ 1 := pow_le_one₀ hϰ.1.le (hϰ.2.le.trans (by norm_num))
  have hMass {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) {E : Set ℝ}
      (hEm : MeasurableSet E) (hE : E ⊆ Ioo 0 t) :
      (∫⁻ u in Prod.fst ⁻¹' E, ‖h t x u‖ₑ) ≤ ENNReal.ofReal U * ∫⁻ s in E, f t s := by
    have hHsm := (weightedMean_raw_aesm I hχ le_rfl hκ hκ₁ hI Q k ht x).mono_measure
      (Measure.restrict_mono (preimage_mono hE) le_rfl)
    have he : Prod.fst ⁻¹' E = E ×ˢ (univ : Set Torus2) := by ext u; simp
    have hprod := Measure.restrict_prod_eq_prod_univ (μ := (volume : Measure ℝ))
      (ν := (volume : Measure Torus2)) E
    change AEStronglyMeasurable _ (((volume : Measure ℝ).prod
      (volume : Measure Torus2)).restrict (Prod.fst ⁻¹' E)) at hHsm
    change (∫⁻ u in Prod.fst ⁻¹' E, ‖h t x u‖ₑ ∂((volume : Measure ℝ).prod
      (volume : Measure Torus2))) ≤ _
    rw [he, ← hprod] at hHsm ⊢
    rw [lintegral_prod _ hHsm.enorm]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hEm] with s hs
    have hs' := hE hs
    exact weightedMean_spatial_mass hIT hΓ hD.le hc hs'.1 hs'.2
      (ht.2.trans hIT₁) x (hH := fun y => hRows I le_rfl
        ⟨hκ.le, hκ'.trans (by norm_num)⟩ hI hs'.1 hs'.2 ht.2 k x y)
  have hFull {t : ℝ} (ht : t ∈ Ioc 0 I.T) :
      (∫⁻ s in Ioo 0 t, f t s) ≤ ENNReal.ofReal (64 * I.T ^ (-(1 - 2 * κ) / 2) *
        t ^ (-κ) * |Real.log t|) := by
    have hΓt : Γ ≤ t⁻¹ := by
      refine (Real.rpow_le_rpow_of_nonpos ht.1 ht.2
        (neg_nonpos.mpr (by unfold deltaLossOf; positivity))).trans ?_
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hIT₁) (by linarith)
    obtain ⟨hi, hb⟩ := timeDensity_integral_le ht.1 ht.2 hIT' ⟨hκ.le, hκ'⟩ hΓ hΓt
    dsimp only [f]
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
        timeDensity_nonneg hIT.le hΓ hs.1.le hs.2.le)]
    exact ENNReal.ofReal_le_ofReal hb
  have hTraceI {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
      IntegrableOn (h t x) (Prod.fst ⁻¹' Ioo 0 t) := by
    refine ⟨weightedMean_raw_aesm I hχ le_rfl hκ hκ₁ hI Q k ht x, hasFiniteIntegral_iff_enorm.2 ?_⟩
    exact lt_of_le_of_lt
      ((hMass ht x measurableSet_Ioo Subset.rfl).trans (mul_le_mul_right (hFull ht) _))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  let ψ (m : ℕ) (t : ℝ) := ENNReal.ofReal (t ^ κ * U) * ∫⁻ s in shortSource m t, f t s
  have hScale {t : ℝ} (ht : t ∈ Ioc 0 I.T) :
      ENNReal.ofReal (t ^ κ * U) * (∫⁻ s in Ioo 0 t, f t s) ≤
        ENNReal.ofReal (V * |Real.log t|) := by
    refine (mul_le_mul_right (hFull ht) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.1.le _) hU)]
    congr 1
    dsimp only [V, U]
    rw [show t ^ κ * (B * Γ ^ 3) *
        (64 * I.T ^ (-(1 - 2 * κ) / 2) * t ^ (-κ) * |Real.log t|) =
          (t ^ κ * t ^ (-κ)) * ((64 * B) * Γ ^ 3 * I.T ^ (-(1 - 2 * κ) / 2) *
            |Real.log t|) by ring,
      ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, one_mul]
  have hDiff (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 I.T) (x : Torus2) :
      ‖F m t x - G t x‖ₑ ≤ ψ m t := by
    change ‖t ^ κ • _ - t ^ κ • _‖ₑ ≤ _
    rw [← smul_sub, enorm_smul, Real.enorm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    have he := (weightedMean_regulated_bounds I hχ le_rfl hκ hκ₁ hI Q k ht x
      (hTraceI ht x) m).2
    refine (mul_le_mul_right (he.trans (hMass ht x
      (measurableSet_Ioo.inter measurableSet_Ioo) inter_subset_left)) _).trans_eq ?_
    dsimp only [ψ]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), mul_assoc]
  refine ⟨fun m t ht x => ?_, ?_⟩
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ V * |Real.log t|)).1
    change ENNReal.ofReal ‖t ^ κ • cutoffQuadraticForcingMean I Q k m t x‖ ≤ _
    rw [ofReal_norm, enorm_smul, Real.enorm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    have h := (weightedMean_regulated_bounds I hχ le_rfl hκ hκ₁ hI Q k ht x
      (hTraceI ht x) m).1
    exact (mul_le_mul_right (h.trans (hMass ht x measurableSet_Ioo Subset.rfl)) _).trans (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
      exact hScale ht)
  have hFm (m : ℕ) : AEStronglyMeasurable (Function.uncurry (F m)) (μ.prod volume) := by
    let e := Prod.map (Subtype.val : Ioc (0 : ℝ) I.T → ℝ) (id : Torus2 → Torus2)
    have he : MeasurableEmbedding e := (MeasurableEmbedding.subtype_coe
      (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) I.T))).prodMap
      (MeasurableEmbedding.id : MeasurableEmbedding (id : Torus2 → Torus2))
    have hm := stronglyMeasurable_weightedCutoffQuadraticForcingMean
      I hχ le_rfl hκ hκ₁ hI Q k m κ
    let H := Function.extend e (fun p => F m p.1 p.2) (fun _ => 0)
    have hHm : StronglyMeasurable H := he.stronglyMeasurable_extend hm stronglyMeasurable_const
    refine hHm.aestronglyMeasurable.congr ?_
    have hmem : ∀ᵐ p ∂μ.prod (volume : Measure Torus2), p.1 ∈ Ioc 0 I.T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    exact he.injective.extend_apply _ _ (⟨p.1, hp⟩, p.2)
  have hGm : AEStronglyMeasurable (Function.uncurry G) (μ.prod volume) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop hFm
    have hmem : ∀ᵐ p ∂μ.prod (volume : Measure Torus2), p.1 ∈ Ioc 0 I.T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    exact (cutoffQuadraticForcingMean_weighted_of_integrable_kernelTrace
      I hχ le_rfl hκ hκ₁ hI Q k hp p.2 κ (stdOrthonormalBasis ℝ Y)
      (hTraceI hp p.2)).2
  refine ⟨hGm, fun q hq => ?_⟩
  have htail {t : ℝ} (ht : t ∈ Ioc 0 I.T) : Tendsto (fun m => ψ m t) atTop (𝓝 0) := by
    have hfinite : (∫⁻ s in Ioo 0 t, f t s) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFull ht)
    have hSmallSet : Tendsto (fun m => (volume.restrict (Ioo 0 t)) (shortSource m t))
        atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp molLag_tendsto)
      · exact .of_forall fun _ => zero_le
      · refine .of_forall fun m => (Measure.restrict_le_self _).trans
          ((measure_mono inter_subset_right).trans_eq ?_)
        rw [Real.volume_Ioo]
        congr 1
        ring
    have he (m : ℕ) : (volume.restrict (Ioo 0 t)).restrict (shortSource m t) =
        volume.restrict (shortSource m t) := by
      rw [Measure.restrict_restrict (show MeasurableSet (shortSource m t) from
        measurableSet_Ioo.inter measurableSet_Ioo),
        inter_eq_left.mpr (show shortSource m t ⊆ Ioo 0 t from inter_subset_left)]
    have h := tendsto_setLIntegral_zero hfinite hSmallSet
    simp_rw [he] at h
    simpa only [ψ, mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  have hψ (m : ℕ) : Measurable (ψ m) := by
    apply ((measurable_id.pow_const _).mul measurable_const).ennreal_ofReal.mul
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ shortSource m p.1} :=
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)).inter
        ((measurableSet_lt (measurable_fst.sub_const _) measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
    have hm := ((timeDensity_measurable I.T κ Γ).ennreal_ofReal.indicator hs).lintegral_prod_right'
      (ν := (volume : Measure ℝ))
    convert hm using 1
    funext t
    rw [← lintegral_indicator (show MeasurableSet (shortSource m t) from
      measurableSet_Ioo.inter measurableSet_Ioo)]
    exact lintegral_congr fun s => by
      by_cases hs' : s ∈ shortSource m t <;> simp [hs', f]
  let P (m : ℕ) (t : ℝ) := eLpNorm (F m t - G t) ⊤ volume
  have hP (m : ℕ) : AEStronglyMeasurable (P m) μ :=
    para_spatialNorm_aesm ((hFm m).sub hGm)
  have hLe (m : ℕ) : P m ≤ᵐ[μ] ψ m := by
    have hm := (hFm m).sub hGm
    filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ae_of_ae_prod hm.ae_eq_mk]
      with t ht he
    have hs := hm.stronglyMeasurable_mk.comp_measurable
      (measurable_const.prodMk measurable_id : Measurable fun x : Torus2 => (t, x))
    have he' : F m t - G t =ᵐ[(volume : Measure Torus2)]
        fun x => hm.mk (Function.uncurry (F m) - Function.uncurry G) (t, x) := he
    unfold P
    rw [eLpNorm_exponent_top (hs.aestronglyMeasurable.congr he'.symm)]
    exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun x => hDiff m ht x)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq₀).ne'
  have hR (m : ℕ) : eLpNorm (P m) (ENNReal.ofReal q) μ ≤
      eLpNorm (ψ m) (ENNReal.ofReal q) μ := by
    apply eLpNorm_mono_enorm_ae (hP m)
    exact (hLe m).mono fun _ ht => by simpa only [enorm_eq_self] using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ => zero_le) (.of_forall hR)
  have hpe (m : ℕ) : eLpNorm (ψ m) (ENNReal.ofReal q) μ =
      (∫⁻ t, ψ m t ^ q ∂μ) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ENNReal.ofReal_ne_top
      (hψ m).aestronglyMeasurable, ENNReal.toReal_ofReal hq₀.le]
    simp only [enorm_eq_self]
  simp_rw [hpe]
  let M (t : ℝ) := V * Real.log t
  have hM : MemLp M (ENNReal.ofReal q) μ := (weightedMean_log_memLp hIT₁ hq₀).const_mul V
  have hFin : (∫⁻ t, ‖M t‖ₑ ^ q ∂μ) ≠ ⊤ := by
    intro hInf
    have h := hM.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp ENNReal.ofReal_ne_top hM.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq₀.le, hInf, ENNReal.top_rpow_of_pos (by positivity)] at h
    exact h rfl
  have hConv : Tendsto (fun m => ∫⁻ t, ψ m t ^ q ∂μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
      (μ := μ) (F := fun m t => ψ m t ^ q) (f := fun _ => 0)
      (fun t => ‖M t‖ₑ ^ q) (fun m => (hψ m).pow_const q)
      (fun m => (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        ENNReal.rpow_le_rpow (by
          dsimp only [ψ]
          rw [show ‖M t‖ₑ = ENNReal.ofReal (V * |Real.log t|) by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hV] ]
          exact (mul_le_mul_right (lintegral_mono_set inter_subset_left) _).trans (hScale ht))
          hq₀.le) hFin ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
            simpa only [ENNReal.zero_rpow_of_pos hq₀] using (htail ht).ennrpow_const q)
  simpa only [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / q)] using
    hConv.ennrpow_const (1 / q)
end YangMillsGlobal.Proofs.CutoffEnhancement
