/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
public import YangMillsGlobal.Stochastic.CutoffParaMeanDefect
public import YangMillsGlobal.LocalTheory.WeightedSchauderAssembly

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureDifferenceAllOrders
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.FlatCovHeatKernel
import YangMillsGlobal.Heat.KernelCurvatureDifference
import YangMillsGlobal.Heat.KernelSpaceTimeWords
import YangMillsGlobal.Heat.OneFormComponentKernel
import YangMillsGlobal.Heat.ParametrixLeadingGradient
import YangMillsGlobal.Heat.ParametrixLeadingValue
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.Heat.TerminalCurvatureDifferenceBounds
import YangMillsGlobal.Heat.TimeReflectionCurvatureNorm
import YangMillsGlobal.LocalTheory.SpaceTimeWordCalculus
import YangMillsGlobal.LocalTheory.ShortLagCurvature
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundInitialClass

/-! # Pointwise estimates for the cutoff paracontrolled mean -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology TensorProduct

namespace YangMillsGlobal.Proofs.CutoffEnhancement

local notation "Cell" => (Fin 2 → ℝ)
local notation "Point" => (ℝ × Torus2)

private theorem para_centredLift_eq_of_norm_sub_lt_pi {y x : Cell}
    (h : ‖x - y‖ < Real.pi) : centredCellLift y (torusProj x) = x := by
  apply centredCellLift_torusProj
  intro i
  have hi := (norm_le_pi_norm (x - y) i).trans_lt h
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hi
  exact ⟨by linarith only [hi.1], by linarith only [hi.2]⟩

/-- Internal (#106). The three source-centred displacements of a short torus
triangle are differences of lifts in a single chart centred at the middle point. -/
theorem para_commonChart (x z y : Torus2) (ζ : Cell) (hζ : torusProj ζ = z)
    (hx : dist x z < 1 / 20) (hy : dist y z < 1 / 20) :
    let ξ := centredCellLift ζ x
    let υ := centredCellLift ζ y
    torusProj ξ = x ∧ torusProj υ = y ∧
      centredCellLift υ x = ξ ∧ centredCellLift υ z = ζ ∧
      ‖ξ - ζ‖ = dist x z ∧ ‖ζ - υ‖ = dist z y ∧ ‖ξ - υ‖ = dist x y := by
  intro ξ υ
  have hξ : torusProj ξ = x := torusProj_centredCellLift _ _
  have hυ : torusProj υ = y := torusProj_centredCellLift _ _
  have hξζ : ‖ξ - ζ‖ = dist x z := by
    rw [dist_eq_norm, ← hζ, ← norm_centredCellLift_sub]
  have hυζ : ‖υ - ζ‖ = dist y z := by
    rw [dist_eq_norm, ← hζ, ← norm_centredCellLift_sub]
  have hζυ : ‖ζ - υ‖ = dist z y := by rw [norm_sub_rev, hυζ, dist_comm]
  have hξυ : ‖ξ - υ‖ ≤ ‖ξ - ζ‖ + ‖ζ - υ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hL₁ : centredCellLift υ x = ξ := hξ ▸
    para_centredLift_eq_of_norm_sub_lt_pi (by
      rw [hξζ, hζυ, dist_comm z y] at hξυ
      linarith only [hξυ, hx, hy, Real.pi_gt_three])
  have hL₂ : centredCellLift υ z = ζ := hζ ▸
    para_centredLift_eq_of_norm_sub_lt_pi (by
      rw [hζυ, dist_comm z y]
      exact hy.trans (by linarith only [Real.pi_gt_three]))
  refine ⟨hξ, hυ, hL₁, hL₂, hξζ, hζυ, ?_⟩
  rw [← hL₁, norm_centredCellLift_sub, hυ, dist_eq_norm]

/-- Internal (#106). The far part of the triangle Gaussian gains one total lag. -/
theorem para_farTriangleGaussian_le {a b c r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hr : 0 < r)
    (x z y : Torus2) (hfar : r ≤ dist x z ∨ r ≤ dist z y ∨ r ≤ dist x y) :
    let Q := dist x z ^ 2 / a + dist z y ^ 2 / b + dist x y ^ 2 / (a + b)
    Real.exp (-c * Q) ≤ (2 / (c * r ^ 2)) * (a + b) * Real.exp (-c * Q / 2) := by
  intro Q
  let φ (u : Cell) := if ‖u‖ < r then (1 : ℝ) else 0
  let z₀ := centredCellLift 0 z
  let y₀ := centredCellLift 0 y
  let U (i : Fin 3) : Cell := ![centredCellLift z₀ x - z₀,
    centredCellLift y₀ z - y₀, centredCellLift y₀ x - y₀] i
  let lag (i : Fin 3) : ℝ := ![a, b, a + b] i
  have hφ (u : Cell) : φ u ∈ Icc (0 : ℝ) 1 := by
    by_cases h : ‖u‖ < r <;> simp [φ, h]
  have hLag (i : Fin 3) : lag i ∈ Ioc 0 (a + b) := by
    fin_cases i <;> simp [lag, ha, hb, add_pos ha hb, ha.le, hb.le]
  have hα : ‖centredCellLift z₀ x - z₀‖ = dist x z := by
    rw [norm_centredCellLift_sub, torusProj_centredCellLift, dist_eq_norm]
  have hβ : ‖centredCellLift y₀ z - y₀‖ = dist z y := by
    rw [norm_centredCellLift_sub, torusProj_centredCellLift, dist_eq_norm]
  have hγ : ‖centredCellLift y₀ x - y₀‖ = dist x y := by
    rw [norm_centredCellLift_sub, torusProj_centredCellLift, dist_eq_norm]
  have hprod : (∏ i, φ (U i)) = 0 := by
    rcases hfar with h | h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [U, φ, hα, not_lt.mpr h])
    · exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [U, φ, hβ, not_lt.mpr h])
    · exact Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [U, φ, hγ, not_lt.mpr h])
  have h := paraSpatialCutoff_error_mul_gaussian_le (add_pos ha hb) hc hr φ hφ
    (fun u hu => ite_eq_left hu) U lag hLag
  simpa only [Fin.sum_univ_three, U, lag, Matrix.cons_val_zero, Matrix.cons_val_one,
    show (2 : Fin 3) = Fin.succ 1 by decide, Matrix.cons_val_succ, hα, hβ, hγ,
    hprod, zero_sub, abs_neg, abs_one, one_mul, Q, neg_mul] using h

private theorem para_parametrix_min_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    min 1 (X ^ 2 + X + Y) ≤ 2 * X + Y := by
  by_cases h : X ≤ 1
  · exact (min_le_right _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_left h hX])
  · exact (min_le_left _ _).trans (by linarith only [lt_of_not_ge h, hY])

/-- Internal (#106). The linearized parametrix error on any leg is bounded by
the same two powers of the earliest time and the total lag. -/
theorem para_legTimeGain_le {κ s s₀ τ w T : ℝ} (hκ : κ ∈ Icc 0 (1 / 2))
    (hs₀ : 0 < s₀) (hs : s₀ ≤ s) (hsT : s₀ ≤ T)
    (hτ : 0 < τ) (hτw : τ ≤ w) (hwT : w ≤ T) :
    let β := 1 / 2 - κ
    T ^ (-β) * s ^ (-κ) * Real.sqrt τ + T ^ (-β) * τ ^ β ≤
      2 * T ^ (-(1 - 4 * κ) / 2) * s₀ ^ (-κ) * w ^ β := by
  intro β
  have hw := hτ.trans_le hτw
  have hT := hw.trans_le hwT
  have hβ : 0 ≤ β := sub_nonneg.mpr hκ.2
  have h₁ : w ^ κ ≤ T ^ κ := Real.rpow_le_rpow hw.le hwT hκ.1
  have h₂ : s ^ (-κ) ≤ s₀ ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos hs₀ hs (neg_nonpos.mpr hκ.1)
  have h₃ : 1 ≤ T ^ κ * s₀ ^ (-κ) := by
    have h := (Real.rpow_le_rpow hs₀.le hsT hκ.1)
    calc
      1 = s₀ ^ κ * s₀ ^ (-κ) := by rw [← Real.rpow_add hs₀, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs₀.le _)
  have hex : -(1 - 4 * κ) / 2 = -β + κ := by dsimp [β]; ring
  have hA : T ^ (-β) * s ^ (-κ) * Real.sqrt τ ≤
      T ^ (-β + κ) * s₀ ^ (-κ) * w ^ β := by
    calc
      _ ≤ T ^ (-β) * s₀ ^ (-κ) * Real.sqrt w := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hT.le _)
        · exact Real.sqrt_le_sqrt hτw
        · positivity
        · positivity
      _ = T ^ (-β) * s₀ ^ (-κ) * (w ^ κ * w ^ β) := by
        rw [← Real.rpow_add hw, Real.sqrt_eq_rpow, show κ + β = 1 / 2 by dsimp [β]; ring]
      _ ≤ T ^ (-β) * s₀ ^ (-κ) * (T ^ κ * w ^ β) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hw.le _))
          (by positivity)
      _ = _ := by rw [Real.rpow_add hT]; ring
  have hB : T ^ (-β) * τ ^ β ≤ T ^ (-β + κ) * s₀ ^ (-κ) * w ^ β := by
    calc
      _ ≤ T ^ (-β) * w ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le hτw hβ) (Real.rpow_nonneg hT.le _)
      _ ≤ (T ^ (-β) * w ^ β) * (T ^ κ * s₀ ^ (-κ)) :=
        le_mul_of_one_le_right (by positivity) h₃
      _ = _ := by rw [Real.rpow_add hT]; ring
  rw [hex]
  exact (add_le_add hA hB).trans_eq (by ring)

section Background

variable {n : ℕ} {𝔤 V Ω : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}

private noncomputable def para_curvatureMass (I : Inputs S χ Ω) (ϰ : ℝ) : ℝ≥0∞ :=
  curvNorm S I.B (fun t x i j => t ^ (-(1 / 2 - kappaOf ϰ)) • curvature S (I.B t) x i j) 0 I.T 1

private noncomputable def para_curvatureSize (I : Inputs S χ Ω) (ϰ : ℝ) : ℝ≥0∞ :=
  1 + curvNorm S I.B (fun r => curvature S (I.B r)) 0 I.T 100 +
    ENNReal.ofReal (I.T ^ (1 / 2 - kappaOf ϰ)) * para_curvatureMass I ϰ

private theorem para_loss_split (I : Inputs S χ Ω) (C₀ ϰ : ℝ) :
    lossFactor S C₀ ϰ I.T I.B =
      gronwallFactor C₀ (fun r => curvature S (I.B r)) 0 I.T *
        para_curvatureSize I ϰ ^ (100 : ℕ) := by
  rw [lossFactor, para_curvatureSize, para_curvatureMass, roughDataWeightOf,
    show (1 - 2 * kappaOf ϰ) / 2 = 1 / 2 - kappaOf ϰ by ring,
    show -(1 - 2 * kappaOf ϰ) / 2 = -(1 / 2 - kappaOf ϰ) by ring]

private theorem para_admissible_curvatureSize (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hI : I.Admissible C₀ ϰ T₀) :
    let P := para_curvatureSize I ϰ
    let W := para_curvatureMass I ϰ
    let F := fun r => curvature S (I.B r)
    let β := 1 / 2 - kappaOf ϰ
    1 ≤ P ∧ P ≠ ⊤ ∧
      W ≤ ENNReal.ofReal (I.T ^ (-β) * P.toReal) ∧
      ∀ s t : ℝ, 0 ≤ s → t ≤ I.T → ∀ k : ℕ, k ≤ 100 →
        gronwallFactor C₀ F s t * P ^ k ≤ ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) := by
  intro P W F β
  have hT := hI.2.2.1.1
  have hP₁ : 1 ≤ P := le_self_add.trans le_self_add
  have hPP : P ≤ P ^ (100 : ℕ) := by
    simpa only [pow_one] using
      (pow_le_pow_right' hP₁ (by norm_num : 1 ≤ (100 : ℕ)))
  have hG : 1 ≤ gronwallFactor C₀ F 0 I.T := one_le_gronwallFactor hC₀ _ _ _
  have hl := hI.2.2.2.2.2.1
  rw [para_loss_split] at hl
  change gronwallFactor C₀ F 0 I.T * P ^ (100 : ℕ) ≤ _ at hl
  have hP₀ : P ≠ ⊤ :=
    (hPP.trans ((le_mul_of_one_le_left zero_le hG).trans hl) |>.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hP₁, hP₀, ?_, ?_⟩
  · have hW : ENNReal.ofReal (I.T ^ β) * W ≤ P := le_add_self
    calc
      W = ENNReal.ofReal (I.T ^ (-β)) * (ENNReal.ofReal (I.T ^ β) * W) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (I.T ^ (-β)) * P := mul_le_mul_right hW _
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hP₀]
  · intro s t hs ht k hk
    exact (mul_le_mul' (gronwallFactor_mono_interval hC₀ F hs ht)
      (pow_le_pow_right' hP₁ hk)).trans hl

private theorem para_curvatureNorm_le_size (I : Inputs S χ Ω) (ϰ : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ I.T) {k : ℕ} (hk : k ≤ 100) :
    1 + curvNorm S I.B (fun r => curvature S (I.B r)) s t k ≤ para_curvatureSize I ϰ := by
  have h := (curvNorm_mono_interval S I.B (fun r => curvature S (I.B r)) hs ht k).trans
    (curvNorm_mono_k S I.B (fun r => curvature S (I.B r)) 0 I.T hk)
  exact (add_le_add_right h 1).trans le_self_add

private theorem para_short_curvatureNorm_le (S : YMHSetting n 𝔤 V) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {C₀ ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → 0 ≤ C₀ → kappaOf ϰ ∈ Icc 0 (1 / 2) →
        0 ≤ s → s < t → t ≤ I.T →
          let β := 1 / 2 - kappaOf ϰ
          curvNorm S I.B (fun r => curvature S (I.B r)) s t 1 ≤
            ENNReal.ofReal (D * (t - s) ^ β * (I.T ^ (-β) *
              (para_curvatureSize I ϰ).toReal)) := by
  obtain ⟨D, hD, h⟩ := exists_curvNorm_subslab_le_strongerCurvNorm_internal S
  refine ⟨D, hD, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hI hC₀ hκ hs hst ht β
  have hα : 2 * kappaOf ϰ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hb : (1 - 2 * kappaOf ϰ) / 2 = 1 / 2 - kappaOf ϰ := by ring
  have H := h hs hst ht hα hI.2.2.2.2.1.1.2.1
  rw [hb, show -(1 - 2 * kappaOf ϰ) / 2 = -(1 / 2 - kappaOf ϰ) by ring] at H
  refine H.trans ?_
  have hD₀ : 0 ≤ D * (t - s) ^ β := mul_nonneg hD.le
    (Real.rpow_nonneg (sub_nonneg.mpr hst.le) _)
  exact (mul_le_mul_right (para_admissible_curvatureSize I hC₀ hI).2.2.1 _).trans_eq
    (by rw [← ENNReal.ofReal_mul hD₀])

private theorem para_timeConnection_and_curvatureL2_le (S : YMHSetting n 𝔤 V) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {C₀ ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → 0 ≤ C₀ → kappaOf ϰ ∈ Icc 0 (1 / 2) →
        0 < s → s < t → t ≤ I.T →
          let β := 1 / 2 - kappaOf ϰ
          let A := ∫ r in s..t, ⨆ x : Torus2, ‖covDivCurvature S (I.B r) x‖
          let G := Real.sqrt (∫ r in s..t, (⨆ x : Torus2, ‖curvature S (I.B r) x 0 1‖) ^ 2)
          A + G ≤ D * s ^ (-kappaOf ϰ) * (I.T ^ (-β) * (para_curvatureSize I ϰ).toReal) := by
  obtain ⟨D, hD, hTime⟩ := exists_timeConnection_L1_le_strongerCurvNorm_internal S
  refine ⟨D + 1, by positivity, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hI hC₀ hκ hs hst ht β A G
  have hα : 2 * kappaOf ϰ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hβ : -(1 - 2 * kappaOf ϰ) / 2 = -(1 / 2 - kappaOf ϰ) := by ring
  have hα₂ : -(2 * kappaOf ϰ) / 2 = -kappaOf ϰ := by ring
  obtain ⟨_, _, hW, _⟩ := para_admissible_curvatureSize I hC₀ hI
  let M := I.T ^ (-β) * (para_curvatureSize I ϰ).toReal
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hI.2.2.1.1.le _) ENNReal.toReal_nonneg
  have hsκ : 0 ≤ s ^ (-kappaOf ϰ) := Real.rpow_nonneg hs.le _
  have hA : A ≤ D * s ^ (-kappaOf ϰ) * M := by
    have h₁ : ENNReal.ofReal A ≤
        ∫⁻ r in Icc s t, ⨆ x : Torus2, ENNReal.ofReal ‖covDivCurvature S (I.B r) x‖ :=
      (ofReal_intervalIntegral_le_lintegral hst.le
        (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)).trans
        (lintegral_mono fun _ => ofReal_iSup_le_iSup_ofReal _)
    have h₂ := hTime hs hst.le ht hα hI.2.2.2.2.1.1.2.1
    rw [hβ, hα₂] at h₂
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hD.le hsκ) hM)).mp
      (h₁.trans (h₂.trans ?_))
    rw [ENNReal.ofReal_mul (mul_nonneg hD.le hsκ)]
    exact mul_le_mul_right hW _
  have hG : G ≤ s ^ (-kappaOf ϰ) * M := by
    let f (r : ℝ) := (⨆ x : Torus2, ‖curvature S (I.B r) x 0 1‖) ^ 2
    have hInt : 0 ≤ ∫ r in s..t, f r :=
      intervalIntegral.integral_nonneg_of_forall hst.le fun _ => sq_nonneg _
    have h₁ : ENNReal.ofReal (∫ r in s..t, f r) ≤
        ∫⁻ r in Icc s t, (⨆ x : Torus2,
          ENNReal.ofReal (twoFormNorm (curvature S (I.B r) x))) ^ (2 : ℝ) := by
      refine (ofReal_intervalIntegral_le_lintegral hst.le fun _ _ => sq_nonneg _).trans ?_
      refine lintegral_mono fun r => ?_
      dsimp only [f]
      rw [ENNReal.ofReal_pow (Real.iSup_nonneg fun _ => norm_nonneg _), ENNReal.rpow_two]
      exact pow_le_pow_left' (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (I.B r)) 2
    have h₂ := curvature_L2_le_strongerCurvNorm_internal S hs hst.le ht hα I.B
    rw [hβ, hα₂] at h₂
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hsκ hM)).mp
    change ENNReal.ofReal (Real.sqrt (∫ r in s..t, f r)) ≤ _
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hInt (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_mul hsκ]
    exact ((ENNReal.rpow_le_rpow h₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans h₂).trans
      (mul_le_mul_right hW _)
  exact (add_le_add hA hG).trans_eq (by ring)

private theorem para_parametrixMass_sq (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hI : I.Admissible C₀ ϰ T₀) :
    let β := 1 / 2 - kappaOf ϰ
    let P := para_curvatureSize I ϰ
    (ENNReal.ofReal (I.T ^ β) * para_curvatureMass I ϰ) ^ 2 ≤
      ENNReal.ofReal (P.toReal ^ 2) := by
  intro β P
  have hP : P ≠ ⊤ := (para_admissible_curvatureSize I hC₀ hI).2.1
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hP]
  exact pow_le_pow_left' le_add_self _

private theorem para_legSquare_eq {T s τ κ : ℝ}
    (hT : 0 < T) (hs : 0 < s) (hτ : 0 < τ) :
    let β := 1 / 2 - κ
    let X := T ^ (-β) * s ^ (-κ) * Real.sqrt τ
    (T⁻¹ * τ) ^ (1 - 2 * κ) * s ^ (-(2 * κ)) * τ ^ (2 * κ) = X ^ 2 := by
  intro β X
  have hInv : (T⁻¹) ^ (1 - 2 * κ) = T ^ (-(1 - 2 * κ)) := by
    rw [Real.inv_rpow hT.le, Real.rpow_neg hT.le]
  have hτpow : τ ^ (1 - 2 * κ) * τ ^ (2 * κ) = τ := by
    rw [← Real.rpow_add hτ, sub_add_cancel, Real.rpow_one]
  have hTpow : (T ^ (-β)) ^ 2 = T ^ (-(1 - 2 * κ)) := by
    rw [← Real.rpow_mul_natCast hT.le]
    congr 1
    dsimp [β]
    norm_num
    ring
  have hsPow : (s ^ (-κ)) ^ 2 = s ^ (-(2 * κ)) := by
    rw [← Real.rpow_mul_natCast hs.le]
    congr 1
    norm_num
    ring
  calc
    _ = T ^ (-(1 - 2 * κ)) * s ^ (-(2 * κ)) *
        (τ ^ (1 - 2 * κ) * τ ^ (2 * κ)) := by
          rw [Real.mul_rpow (inv_nonneg.mpr hT.le) hτ.le, hInv]
          ring
    _ = _ := by dsimp only [X]; rw [hτpow, mul_pow, mul_pow, Real.sq_sqrt hτ.le, hTpow, hsPow]

private theorem para_parametrixNumerator_of_admissible (S : YMHSetting n 𝔤 V) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {C₀ ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → 0 ≤ C₀ → kappaOf ϰ ∈ Icc 0 (1 / 2) →
        0 < s → s < t → t ≤ I.T →
          let κ := kappaOf ϰ
          let β := 1 / 2 - κ
          let τ := t - s
          let M := (para_curvatureSize I ϰ).toReal
          let A := ∫ r in s..t, ⨆ x : Torus2, ‖covDivCurvature S (I.B r) x‖
          let G := Real.sqrt (∫ r in s..t, (⨆ x : Torus2, ‖curvature S (I.B r) x 0 1‖) ^ 2)
          let X := I.T ^ (-β) * s ^ (-κ) * Real.sqrt τ
          M ^ 2 * (I.T⁻¹ * τ) ^ (1 - 2 * κ) * s ^ (-(2 * κ)) * τ ^ (2 * κ) +
            (A + G) * Real.sqrt τ ≤ M ^ 2 * (X ^ 2 + D * X) := by
  obtain ⟨D, hD, hTime⟩ := para_timeConnection_and_curvatureL2_le S
  refine ⟨D, hD, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hI hC₀ hκ hs hst ht κ β τ M A G X
  have hT := hI.2.2.1.1
  have hτ : 0 < τ := sub_pos.mpr hst
  obtain ⟨hP₁, hP₀, _, _⟩ := para_admissible_curvatureSize I hC₀ hI
  have hM : 1 ≤ M := by simpa only [M, ENNReal.toReal_one] using ENNReal.toReal_mono hP₀ hP₁
  have hSquare := para_legSquare_eq (κ := κ) hT hs hτ
  have hX : 0 ≤ X := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hs.le _)) (Real.sqrt_nonneg _)
  have hlin : (A + G) * Real.sqrt τ ≤ M ^ 2 * (D * X) := by
    calc
      _ ≤ D * s ^ (-κ) * (I.T ^ (-β) * M) * Real.sqrt τ :=
        mul_le_mul_of_nonneg_right (hTime I hI hC₀ hκ hs hst ht) (Real.sqrt_nonneg _)
      _ = M * (D * X) := by dsimp [X]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ hM (by norm_num))
        (mul_nonneg hD.le hX)
  have hQ : M ^ 2 * (I.T⁻¹ * τ) ^ (1 - 2 * κ) * s ^ (-(2 * κ)) * τ ^ (2 * κ) =
      M ^ 2 * X ^ 2 := by
    calc
      _ = M ^ 2 * ((I.T⁻¹ * τ) ^ (1 - 2 * κ) * s ^ (-(2 * κ)) * τ ^ (2 * κ)) := by ring
      _ = _ := congrArg (fun v : ℝ => M ^ 2 * v) hSquare
  rw [hQ]
  rw [mul_add]
  exact add_le_add_right hlin _

end Background

section Gaussian

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106). The unweighted Gaussian envelope for an order-`k` terminal row. -/
@[expose] noncomputable def paraGaussian (c τ : ℝ) (k : ℕ) (x y : Torus2) : ℝ :=
  τ ^ (-((k : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / τ))

private theorem para_gaussian_eq_sqrt {τ : ℝ} (hτ : 0 < τ) (k : ℕ) (c : ℝ)
    (x y : Torus2) :
    Real.exp (-(c * dist x y ^ 2 / τ)) / Real.sqrt τ ^ (k + 2) =
      paraGaussian c τ k x y := by
  rw [paraGaussian, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ.le, div_eq_mul_inv]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [show (1 / 2 : ℝ) * ((k : ℝ) + 2) = ((k : ℝ) + 2) / 2 by ring]
  rw [← Real.rpow_neg hτ.le, mul_comm, neg_div]

private theorem para_scalarRawGaussian (S : YMHSetting n 𝔤 V) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Z u, act (S.bracket X Z) u = act X (act Z u) - act Z (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {C₀ ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → 0 ≤ C₀ → T₀ ≤ 1 →
        0 < s → s < t → t ≤ I.T →
        ∀ {K : OperatorKernel E}, IsCovHeatKernel act I.T I.B K →
          ∀ (w : List (Fin 2)), w.length ≤ 1 → ∀ x y : Torus2,
            ‖covariantDerivativeKernelWord act (I.B t) (K s y t) w x‖ ≤
              C * I.T ^ (-deltaLossOf ϰ) * paraGaussian (1 / 16) (t - s) w.length x y := by
  obtain ⟨C₀, hC₀, h₀⟩ :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian S act 0
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian S act 1
  refine ⟨2 * max C₀ C₁, by positivity, ?_⟩
  intro χ Ω _ I b ϰ T₀ s t hI hb hT₀ hs hst ht K hK w hw x y
  let k := w.length
  let F := fun r => curvature S (I.B r)
  let P := para_curvatureSize I ϰ
  let τ := t - s
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτ₁ : τ ≤ 1 := (sub_le_self t hs.le).trans (ht.trans (hI.2.2.1.2.trans hT₀))
  have hP₁ : 1 ≤ P := (para_admissible_curvatureSize I hb hI).1
  have hP : P ≤ ENNReal.ofReal (I.T ^ (-deltaLossOf ϰ)) := by
    have hh := (para_admissible_curvatureSize I hb hI).2.2.2 s t hs.le ht 1 (by decide)
    rw [pow_one] at hh
    exact (le_mul_of_one_le_left zero_le (one_le_gronwallFactor hb F s t)).trans hh
  have hcoef : 1 + curvNorm S I.B F s t (k - 1) ^ k ≤ 2 * P := by
    have hk : k ≤ 1 := hw
    interval_cases k
    · simp only [pow_zero, one_add_one_eq_two]
      simpa only [mul_one] using (mul_le_mul_right hP₁ (2 : ℝ≥0∞))
    · simp only [pow_one]
      exact (para_curvatureNorm_le_size I ϰ hs.le ht (by decide : 1 - 1 ≤ 100)).trans
        (le_mul_of_one_le_left zero_le (by norm_num))
  let Q := fun j : ℕ =>
    ENNReal.ofReal (max C₀ C₁) * (1 + curvNorm S I.B F s t (j - 1) ^ j) *
      ENNReal.ofReal (Real.exp (-(dist x y ^ 2) / (16 * τ)) / Real.sqrt τ ^ (j + 2))
  have h : ENNReal.ofReal ‖covariantDerivativeKernelWord act (I.B t) (K s y t) w x‖ ≤ Q k := by
    have hflow := hI.2.2.2.2.1.1.2.1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw with hZero | hOne
    · rw [show k = 0 from hZero]
      exact (h₀ hLie hSkew hflow hK hs hst ht hτ₁ y x w hZero).trans
        (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl) le_rfl)
    · rw [show k = 1 from hOne]
      exact (h₁ hLie hSkew hflow hK hs hst ht hτ₁ y x w hOne).trans
        (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl) le_rfl)
  have hGauss : 0 ≤ paraGaussian (1 / 16 : ℝ) τ k x y :=
    mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)
  have hT := hI.2.2.1.1
  have hMax : 0 ≤ max C₀ C₁ := hC₀.le.trans (le_max_left _ _)
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hT.le _)) hGauss)).mp
  dsimp only [Q] at h
  rw [show -(dist x y ^ 2) / (16 * τ) = -((1 / 16 : ℝ) * dist x y ^ 2 / τ) by
      field_simp,
    para_gaussian_eq_sqrt hτ] at h
  refine h.trans ((mul_le_mul' (mul_le_mul' le_rfl
    (hcoef.trans (mul_le_mul_right hP (2 : ℝ≥0∞)))) le_rfl).trans_eq ?_)
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hT.le _)),
    ENNReal.ofReal_mul (mul_nonneg zero_le_two hMax),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  ac_rfl

/-- Internal (#106). The flat terminal gradient has a global Gaussian bound
on the same torus and with the same volume as the scalar heat flow. -/
theorem exists_abs_paraFlatGradient_le_gaussian (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → ∀ (j : Fin 2) (x y : Torus2),
      |torusPartial j (torusHeatKernel τ) (x - y)| ≤
        C * τ ^ (-(3 / 2 : ℝ)) * Real.exp (-(dist x y ^ 2 / (16 * τ))) := by
  let act : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := 0
  let B : ℝ → Torus2 → OneFormVal 𝔤 := fun _ _ => 0
  have hB : IsYMFlowOn S (Ioc 0 2) B := isYMFlowOn_zero S _
  have hLie : ∀ X Z u, act (S.bracket X Z) u = act X (act Z u) - act Z (act X u) := by
    simp [act]
  have hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v) := by simp [act]
  obtain ⟨⟨p, hp⟩, _⟩ :=
    exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction act hSkew hB.1
  obtain ⟨C, hC, h⟩ :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian S act 1
  refine ⟨C, hC, ?_⟩
  intro τ hτ hτ₁ j x y
  obtain ⟨ν, rfl⟩ := torusProj_surjective y
  let t := 1 + τ
  have hst : (1 : ℝ) < t := by dsimp [t]; linarith
  have ht : t ≤ 2 := by dsimp [t]; linarith
  have hlag : t - 1 = τ := by dsimp [t]; ring
  let y := torusProj ν
  let K := p 1 y t
  have hK (z : Torus2) : K z = torusHeatKernel τ (z - y) • ContinuousLinearMap.id ℝ ℝ := by
    rw [← hlag]
    exact isCovHeatKernel_zero_eq_torusHeatKernel_smul_id hp (by norm_num) hst ht y z
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hMap : ContDiff ℝ (⊤ : ℕ∞) (fun z : Cell => ((1 : ℝ), ν, t, z)) :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hTop : ContDiff ℝ (⊤ : ℕ∞) (K ∘ torusProj) :=
    hp.1.comp_contDiff hMap (fun _ => ⟨by norm_num, hst, ht⟩)
  have hSmooth : ContDiff ℝ 1 (K ∘ torusProj) := hTop.of_le (by simp)
  have hPoint := h hLie hSkew hB hp (by norm_num : 0 < (1 : ℝ)) hst ht
    (by rwa [hlag]) y (torusProj ξ) [j] rfl
  have hzero : (fun r => curvature S (B r)) = 0 := by
    funext r x i j
    simp [B, curvature, torusPartial]
  have hNorm : twoFormNorm (0 : Fin 2 → Fin 2 → 𝔤) = 0 := by simp [twoFormNorm]
  have hD₀ (r : ℝ) (z : Torus2) : twoFormDerivativeWord S B 0 [] r z = 0 := rfl
  have hW (c s r : ℝ) : weightedTwoFormSup S B 0 [] c s r = 0 := by
    simp only [weightedTwoFormSup, hD₀, hNorm, ENNReal.ofReal_zero, iSup_const, mul_zero]
  have hCN : curvNorm S B 0 1 t 0 = 0 := by
    simp [curvNorm, covariantDerivativeWords, hW]
  simp only [hzero, pow_one, hCN, add_zero, mul_one,
    Nat.reduceSub, hlag, Nat.reduceAdd] at hPoint
  let D := covariantDerivativeKernelWord act (B t) K [j] (torusProj ξ)
  have hD (z : Torus2) : K z (1 : ℝ) = torusHeatKernel τ (z - y) := by simp [hK]
  have hDz : |torusPartial j (torusHeatKernel τ) (torusProj ξ - y)| ≤ ‖D‖ := by
    have he : D 1 = torusPartial j (torusHeatKernel τ) (torusProj ξ - y) := by
      change covDTerminalKernel (kernelConnection act (B t) j) j K (torusProj ξ) 1 = _
      rw [covDTerminalKernel_apply _ hSmooth]
      have hCz : kernelConnection act (B t) j (torusProj ξ) = 0 := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [hCz, zero_apply, add_zero, funext hD]
      have hcurve : (fun z : ℝ => torusHeatKernel τ (torusProj ξ +
          Pi.single j (z : AddCircle (2 * Real.pi)) - y)) =
          fun z : ℝ => torusHeatKernel τ (torusProj ξ - y +
            Pi.single j (z : AddCircle (2 * Real.pi))) := by
        funext z
        congr 1
        abel
      rw [torusPartial, torusPartial, hcurve]
    exact he ▸ (by simpa only [Real.norm_eq_abs, abs_one, mul_one] using D.le_opNorm (1 : ℝ))
  have hG : 0 ≤ C * (Real.exp (-(dist (torusProj ξ) y ^ 2) / (16 * τ)) /
      Real.sqrt τ ^ (3 : ℕ)) := by positivity
  rw [← ENNReal.ofReal_mul hC.le] at hPoint
  refine hDz.trans (((ENNReal.ofReal_le_ofReal_iff hG).mp hPoint).trans_eq ?_)
  rw [show -(dist (torusProj ξ) y ^ 2) / (16 * τ) =
    -((1 / 16 : ℝ) * dist (torusProj ξ) y ^ 2 / τ) by field_simp,
    show (3 : ℕ) = 1 + 2 by decide, para_gaussian_eq_sqrt hτ, paraGaussian]
  dsimp only [y]
  norm_num [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

end Gaussian

section SingleLeg

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem para_nearBumps :
    ∃ φ ψ : Cell → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ tsupport φ ⊆ Metric.closedBall 0 (1 / 10) ∧
      (∀ z, ‖z‖ < 1 / 20 → φ z = 1) ∧ (∀ z, |φ z| ≤ 1) ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ tsupport ψ ⊆ {z | ∀ i, |z i| ≤ 1 / 4} ∧
      ∀ᶠ z in 𝓝ˢ (tsupport φ), ψ z = 1 := by
  let b : ContDiffBump (0 : Cell) := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩
  let b' : ContDiffBump (0 : Cell) := ⟨1 / 5, 1 / 4, by norm_num, by norm_num⟩
  have hSupport : tsupport (b : Cell → ℝ) ⊆ Metric.closedBall 0 (1 / 10) := by
    rw [b.tsupport_eq]
  refine ⟨b, b', b.contDiff, hSupport, fun z hz =>
    b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz.le), fun z =>
    (abs_of_nonneg (b.nonneg' z)).trans_le b.le_one, b'.contDiff, ?_, ?_⟩
  · rw [b'.tsupport_eq]
    intro z hz i
    exact (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.mp hz)
  · rw [eventually_nhdsSet_iff_forall]
    intro z hz
    have hz' : z ∈ Metric.ball (0 : Cell) (1 / 5) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_closedBall_zero_iff.mp (hSupport hz)).trans_lt (by norm_num)
    filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with w hw
    exact b'.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)

private theorem para_gaussian_mono_rate {a b τ : ℝ} (hab : a ≤ b) (hτ : 0 < τ)
    (k : ℕ) (x y : Torus2) : paraGaussian b τ k x y ≤ paraGaussian a τ k x y := by
  unfold paraGaussian
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ.le _)
  exact Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (sq_nonneg _)) hτ.le))

/-- Internal (#106). The terminal gradient of the curvature-free leg on the
common chart is approximated by the flat gradient times ray transport, with
the linear lag gain after using its coarse Gaussian bound. -/
theorem exists_para_scalarTerminalGradient_near_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Z u, act (S.bracket X Z) u = act X (act Z u) - act Z (act X u)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {C₀ ϰ T₀ s t : ℝ}, (hAd : I.Admissible C₀ ϰ T₀) → 0 ≤ C₀ → T₀ ≤ 1 →
        kappaOf ϰ ∈ Icc 0 (1 / 2) → (hs : 0 < s) → s < t → t ≤ I.T →
        ∀ {K : OperatorKernel E}, IsCovHeatKernel act I.T I.B K →
          ∀ (i : Fin 2) (y : Cell) (x : Torus2), dist x (torusProj y) < 1 / 20 →
            let hB := hAd.2.2.2.2.1.1.2.1.1.continuousOn.mono
              (prod_mono (show Icc s I.T ⊆ Ioc 0 I.T from fun _ h =>
                ⟨hs.trans_le h.1, h.2⟩) Subset.rfl)
            let τ := t - s
            let β := 1 / 2 - kappaOf ϰ
            let d := centredCellLift y x - y
            let R := transportAlongRay act hSkew hB y τ d 1
            ‖covDTerminalKernel (kernelConnection act (I.B t) i) i (K s (torusProj y) t) x -
                torusPartial i (torusHeatKernel τ) (x - torusProj y) • R‖ ≤
              C * I.T ^ (-deltaLossOf ϰ) * paraGaussian (1 / 64) τ 1 x (torusProj y) *
                (I.T ^ (-β) * s ^ (-kappaOf ϰ) * Real.sqrt τ) := by
  obtain ⟨φ, ψ, hφ, hφs, hNear, hAbs, hψ, hψs, hNest⟩ := para_nearBumps
  obtain ⟨A, hA, hApprox⟩ := exists_norm_paraTerminalGradient_sub_ray_le S act hSkew hLie
    (by norm_num : (0 : ℝ) < 1 / 20) hφ hφs hNear hAbs
  obtain ⟨B, hB₁, hRaw⟩ := para_scalarRawGaussian S act hLie hSkew
  obtain ⟨F, hF, hFlat⟩ := exists_abs_paraFlatGradient_le_gaussian S
  obtain ⟨D, hD, hNum⟩ := para_parametrixNumerator_of_admissible S
  let b := max A (B + F)
  have hb : 0 < b := hA.trans_le (le_max_left _ _)
  refine ⟨b * (2 + D), by positivity, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hI hC₀ hT₀ hκ hs hst ht K hK i y x hNearX
    hB τ β d R
  let k := kappaOf ϰ
  let M := (para_curvatureSize I ϰ).toReal
  let X := I.T ^ (-β) * s ^ (-k) * Real.sqrt τ
  let L := I.T ^ (-deltaLossOf ϰ)
  let G := paraGaussian (1 / 64) τ 1 x (torusProj y)
  let U := covDTerminalKernel (kernelConnection act (I.B t) i) i (K s (torusProj y) t) x
  let p := torusPartial i (torusHeatKernel τ) (x - torusProj y)
  have hT := hI.2.2.1.1
  have hIT₁ := hI.2.2.1.2.trans hT₀
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτ₁ := (sub_le_self t hs.le).trans (ht.trans hIT₁)
  have hα : 2 * k ∈ Icc 0 1 := ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hFlow := hI.2.2.2.2.1.1.2.1
  obtain ⟨hP₁, hP₀, _, hLoss⟩ := para_admissible_curvatureSize I hC₀ hI
  have hM : 1 ≤ M := by simpa only [M, ENNReal.toReal_one] using ENNReal.toReal_mono hP₀ hP₁
  have hML : 1 ≤ M ^ 2 := (one_le_pow₀ hM)
  have hmass := para_parametrixMass_sq I hC₀ hI
  have hβ : (1 - 2 * k) / 2 = β := by dsimp [k, β]; ring
  have hβ' : -(1 - 2 * k) / 2 = -β := by dsimp [k, β]; ring
  have hmass' :
      (ENNReal.ofReal (I.T ^ ((1 - 2 * k) / 2)) *
        curvNorm S I.B (fun r z j l => r ^ (-(1 - 2 * k) / 2) • curvature S (I.B r) z j l)
          0 I.T 1) ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
    rw [hβ, hβ']
    exact hmass
  have hφd : φ d = 1 := by
    apply hNear
    rwa [show ‖d‖ = dist x (torusProj y) from (norm_centredCellLift_sub y x).trans
      (dist_eq_norm _ _).symm]
  have h := hApprox hs hst ht hIT₁ hα hML hFlow hmass' hK hψ
    (by linarith [Real.pi_gt_three]) hψs hNest i y x
  dsimp only at h
  rw [show φ (centredCellLift y x - y) = 1 from hφd, mul_one,
    show ‖x - torusProj y‖ = dist x (torusProj y) from (dist_eq_norm _ _).symm] at h
  have hCoeff : 1 + (curvNorm S I.B (fun r => curvature S (I.B r)) s t 0).toReal ≤ M := by
    have hh := para_curvatureNorm_le_size I ϰ hs.le ht (by decide : 0 ≤ 100)
    have hf : curvNorm S I.B (fun r => curvature S (I.B r)) s t 0 ≠ ⊤ :=
      (le_add_self.trans_lt (hh.trans_lt hP₀.lt_top)).ne
    simpa only [ENNReal.toReal_add ENNReal.one_ne_top hf, ENNReal.toReal_one] using
      ENNReal.toReal_mono hP₀ hh
  have hM₃ : M ^ 3 ≤ L := by
    have hg := hLoss s t hs.le ht 3 (by decide)
    have hr := (le_mul_of_one_le_left (zero_le : 0 ≤ para_curvatureSize I ϰ ^ (3 : ℕ))
      (one_le_gronwallFactor hC₀ _ s t)).trans hg
    simpa only [M, L, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hG : 0 ≤ G := mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)
  have hL : 0 ≤ L := Real.rpow_nonneg hT.le _
  have hStrong : ‖U - p • R‖ ≤ b * L * G * (X ^ 2 + D * X) := by
    have hpow : τ * Real.sqrt τ = Real.sqrt τ ^ (1 + 2 : ℕ) := by
      rw [show (1 + 2 : ℕ) = 2 + 1 by decide, pow_succ, Real.sq_sqrt hτ.le]
    have hg : Real.exp (-(dist x (torusProj y) ^ 2) / (64 * τ)) / (τ * Real.sqrt τ) = G := by
      rw [show -(dist x (torusProj y) ^ 2) / (64 * τ) =
          -((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ) by field_simp,
        hpow]
      exact para_gaussian_eq_sqrt hτ 1 _ _ _
    have hN := hNum I hI hC₀ hκ hs hst ht
    let N := M ^ 2 * (I.T⁻¹ * τ) ^ (1 - 2 * k) * s ^ (-(2 * k)) * τ ^ (2 * k) +
      ((∫ v in s..t, ⨆ z : Torus2, ‖covDivCurvature S (I.B v) z‖) +
        Real.sqrt (∫ v in s..t, (⨆ z : Torus2, ‖curvature S (I.B v) z 0 1‖) ^ 2)) * Real.sqrt τ
    have hn : N ≤ M ^ 2 * (X ^ 2 + D * X) := hN
    have hA₀ : 0 ≤ ∫ v in s..t, ⨆ z : Torus2, ‖covDivCurvature S (I.B v) z‖ :=
      intervalIntegral.integral_nonneg_of_forall hst.le fun _ =>
        Real.iSup_nonneg fun _ => norm_nonneg _
    have hn₀ : 0 ≤ N := by dsimp only [N]; positivity
    have hE : ‖U - p • R‖ ≤ A * (1 + (curvNorm S I.B
        (fun v => curvature S (I.B v)) s t 0).toReal) * G * N := by
      change ‖U - p • R‖ ≤ _ at h ⊢
      exact h.trans_eq (by rw [← hg]; ring)
    refine hE.trans ?_
    calc
      _ ≤ A * M * G * (M ^ 2 * (X ^ 2 + D * X)) := by gcongr
      _ = A * M ^ 3 * G * (X ^ 2 + D * X) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hWeak : ‖U - p • R‖ ≤ b * L * G := by
    have hRaw' : ‖U‖ ≤ B * L * G :=
      (hRaw I hI hC₀ hT₀ hs hst ht hK [i] (by simp) x (torusProj y)).trans
        (mul_le_mul_of_nonneg_left (para_gaussian_mono_rate (by norm_num) hτ 1 x _) (by positivity))
    have hF' : |p| ≤ F * G := by
      refine (hFlat hτ hτ₁ i x (torusProj y)).trans ?_
      have hpG : τ ^ (-(3 / 2 : ℝ)) * Real.exp (-(dist x (torusProj y) ^ 2 / (16 * τ))) =
          paraGaussian (1 / 16) τ 1 x (torusProj y) := by
        rw [paraGaussian, Nat.cast_one, show -((1 : ℝ) + 2) / 2 = -(3 / 2) by norm_num]
        congr 2
        field_simp
      rw [mul_assoc, hpG]
      exact mul_le_mul_of_nonneg_left (para_gaussian_mono_rate (by norm_num) hτ 1 x _) hF.le
    have hR₀ : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => (norm_transportAlongRay_apply act hSkew hB y d
        ⟨hτ.le, sub_le_sub_right ht s⟩ ⟨zero_le_one, le_rfl⟩ v).le.trans_eq (one_mul _).symm)
    have hRL : 1 ≤ L := by
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hIT₁
        (neg_nonpos.mpr (by unfold deltaLossOf; positivity))
    calc
      _ ≤ ‖U‖ + ‖p • R‖ := norm_sub_le _ _
      _ ≤ B * L * G + F * G := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hRaw' ((mul_le_of_le_one_right (abs_nonneg _) hR₀).trans hF')
      _ ≤ B * L * G + F * L * G := by
        exact add_le_add_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF.le hRL) hG) _
      _ = (B + F) * L * G := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  change ‖U - p • R‖ ≤ b * (2 + D) * L * G * X
  have hBnd : ‖U - p • R‖ ≤ (b * L * G) * min 1 (X ^ 2 + X + D * X) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (by simpa only [mul_one] using hWeak) (hStrong.trans ?_)
    gcongr
    linarith
  refine hBnd.trans ((mul_le_mul_of_nonneg_left
    (para_parametrix_min_le hX (mul_nonneg hD.le hX)) (by positivity)).trans_eq ?_)
  ring

/-- Internal (#106). The curvature-free value row has the same linear lag
gain on the common chart as the terminal gradient. -/
theorem exists_para_scalarValue_near_le (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    (hLie : ∀ X Z u, act (S.bracket X Z) u = act X (act Z u) - act Z (act X u)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {C₀ ϰ T₀ s t : ℝ}, (hAd : I.Admissible C₀ ϰ T₀) → 0 ≤ C₀ → T₀ ≤ 1 →
        kappaOf ϰ ∈ Icc 0 (1 / 2) → (hs : 0 < s) → s < t → t ≤ I.T →
        ∀ {K : OperatorKernel E}, IsCovHeatKernel act I.T I.B K →
          ∀ (y : Cell) (x : Torus2), dist x (torusProj y) < 1 / 20 →
            let hB := hAd.2.2.2.2.1.1.2.1.1.continuousOn.mono
              (prod_mono (show Icc s I.T ⊆ Ioc 0 I.T from fun _ h =>
                ⟨hs.trans_le h.1, h.2⟩) Subset.rfl)
            let τ := t - s
            let β := 1 / 2 - kappaOf ϰ
            let R := transportAlongRay act hSkew hB y τ (centredCellLift y x - y) 1
            ‖K s (torusProj y) t x - torusHeatKernel τ (x - torusProj y) • R‖ ≤
              C * I.T ^ (-deltaLossOf ϰ) * paraGaussian (1 / 64) τ 0 x (torusProj y) *
                (I.T ^ (-β) * s ^ (-kappaOf ϰ) * Real.sqrt τ) := by
  obtain ⟨φ, ψ, hφ, hφs, hNear, hAbs, hψ, hψs, hNest⟩ := para_nearBumps
  obtain ⟨A₀, hA₀, hApprox⟩ :=
    exists_norm_covHeatKernel_sub_localizedRayParametrix_le_strongerCurvNorm
    (E := E) (by norm_num : (0 : ℝ) < 1 / 20) hφ hφs hNear hAbs S
  obtain ⟨B, hB₁, hRaw⟩ := para_scalarRawGaussian S act hLie hSkew
  obtain ⟨F, hF, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  obtain ⟨D, hD, hNum⟩ := para_parametrixNumerator_of_admissible S
  let A := A₀ * (1 + ‖act.toContinuousBilinearMap‖) ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  let b := max A (B + F)
  have hb : 0 < b := hA.trans_le (le_max_left _ _)
  refine ⟨b * (2 + D), by positivity, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hI hC₀ hT₀ hκ hs hst ht K hK y x hNearX hB τ β R
  let k := kappaOf ϰ
  let M := (para_curvatureSize I ϰ).toReal
  let X := I.T ^ (-β) * s ^ (-k) * Real.sqrt τ
  let L := I.T ^ (-deltaLossOf ϰ)
  let G := paraGaussian (1 / 64) τ 0 x (torusProj y)
  let p := torusHeatKernel τ (x - torusProj y)
  let U := K s (torusProj y) t x
  have hT := hI.2.2.1.1
  have hIT₁ := hI.2.2.1.2.trans hT₀
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτ₁ := (sub_le_self t hs.le).trans (ht.trans hIT₁)
  have hFlow := hI.2.2.2.2.1.1.2.1
  obtain ⟨hP₁, hP₀, _, hLoss⟩ := para_admissible_curvatureSize I hC₀ hI
  have hM : 1 ≤ M := by simpa only [M, ENNReal.toReal_one] using ENNReal.toReal_mono hP₀ hP₁
  have hα : 2 * k ∈ Icc 0 1 := ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hmass :
      (ENNReal.ofReal (I.T ^ ((1 - 2 * k) / 2)) *
        curvNorm S I.B (fun r z j l => r ^ (-(1 - 2 * k) / 2) • curvature S (I.B r) z j l)
          0 I.T 1) ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
    rw [show (1 - 2 * k) / 2 = β by dsimp [k, β]; ring,
      show -(1 - 2 * k) / 2 = -β by dsimp [k, β]; ring]
    exact para_parametrixMass_sq I hC₀ hI
  let d := centredCellLift y x - y
  have hφd : φ d = 1 := by
    apply hNear
    rwa [show ‖d‖ = dist x (torusProj y) from (norm_centredCellLift_sub y x).trans
      (dist_eq_norm _ _).symm]
  have hψd : ψ d = 1 := by
    have hd : d ∈ tsupport φ := subset_tsupport _ (Function.mem_support.mpr (hφd ▸ one_ne_zero))
    exact (hNest.filter_mono (nhds_le_nhdsSet hd)).self_of_nhds
  have h := hApprox act hSkew (fun a c => ContinuousLinearMap.ext (hLie a c))
    hs hst ht hIT₁ hα (one_le_pow₀ hM) hFlow hmass hK y hψ
    (by linarith [Real.pi_gt_three]) hψs hNest x
  dsimp only at h
  rw [show φ (centredCellLift y x - y) = 1 from hφd, mul_one, localizedRayTransportOperator,
    show ψ (centredCellLift y x - y) = 1 from hψd, one_smul,
    show ‖x - torusProj y‖ = dist x (torusProj y) from (dist_eq_norm _ _).symm] at h
  have hM₂ : M ^ 2 ≤ L := by
    have hg := hLoss s t hs.le ht 2 (by decide)
    have hr := (le_mul_of_one_le_left (zero_le : 0 ≤ para_curvatureSize I ϰ ^ (2 : ℕ))
      (one_le_gronwallFactor hC₀ _ s t)).trans hg
    simpa only [M, L, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hG : 0 ≤ G := mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)
  have hL : 0 ≤ L := Real.rpow_nonneg hT.le _
  have hStrong : ‖U - p • R‖ ≤ b * L * G * (X ^ 2 + D * X) := by
    have hg : Real.exp (-(dist x (torusProj y) ^ 2) / (64 * τ)) / τ = G := by
      rw [show -(dist x (torusProj y) ^ 2) / (64 * τ) =
          -((1 / 64 : ℝ) * dist x (torusProj y) ^ 2 / τ) by field_simp]
      simpa only [Nat.zero_add, Real.sq_sqrt hτ.le] using
        para_gaussian_eq_sqrt hτ 0 (1 / 64) x (torusProj y)
    let N := M ^ 2 * (I.T⁻¹ * τ) ^ (1 - 2 * k) * s ^ (-(2 * k)) * τ ^ (2 * k) +
      ((∫ v in s..t, ⨆ z : Torus2, ‖covDivCurvature S (I.B v) z‖) +
        Real.sqrt (∫ v in s..t, (⨆ z : Torus2, ‖curvature S (I.B v) z 0 1‖) ^ 2)) * Real.sqrt τ
    have hn : N ≤ M ^ 2 * (X ^ 2 + D * X) := hNum I hI hC₀ hκ hs hst ht
    have hE : ‖U - p • R‖ ≤ A * G * N := h.trans_eq (by rw [← hg]; ring)
    refine hE.trans (le_trans (mul_le_mul_of_nonneg_left hn (mul_nonneg hA.le hG)) ?_)
    calc
      _ = A * M ^ 2 * G * (X ^ 2 + D * X) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hWeak : ‖U - p • R‖ ≤ b * L * G := by
    have hRaw' : ‖U‖ ≤ B * L * G :=
      (hRaw I hI hC₀ hT₀ hs hst ht hK [] (by simp) x (torusProj y)).trans
        (mul_le_mul_of_nonneg_left (para_gaussian_mono_rate (by norm_num) hτ 0 x _) (by positivity))
    have hF' : p ≤ F * G := by
      refine (hFlat hτ hτ₁ (x - torusProj y)).trans ?_
      have hpG : Real.exp (-‖x - torusProj y‖ ^ 2 / (8 * τ)) / τ =
          paraGaussian (1 / 8) τ 0 x (torusProj y) := by
        rw [show ‖x - torusProj y‖ = dist x (torusProj y) from (dist_eq_norm _ _).symm,
          show -dist x (torusProj y) ^ 2 / (8 * τ) =
            -((1 / 8 : ℝ) * dist x (torusProj y) ^ 2 / τ) by field_simp]
        simpa only [Nat.zero_add, Real.sq_sqrt hτ.le] using
          para_gaussian_eq_sqrt hτ 0 (1 / 8) x (torusProj y)
      rw [mul_div_assoc, hpG]
      exact mul_le_mul_of_nonneg_left (para_gaussian_mono_rate (by norm_num) hτ 0 x _) hF.le
    have hR₀ : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => (norm_transportAlongRay_apply act hSkew hB y d
        ⟨hτ.le, sub_le_sub_right ht s⟩ ⟨zero_le_one, le_rfl⟩ v).le.trans_eq (one_mul _).symm)
    have hRL : 1 ≤ L := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hT hIT₁
      (neg_nonpos.mpr (by unfold deltaLossOf; positivity))
    have hp₀ : 0 ≤ p := (torusHeatKernel_pos hτ _).le
    calc
      _ ≤ ‖U‖ + ‖p • R‖ := norm_sub_le _ _
      _ ≤ B * L * G + F * G := by
        rw [norm_smul, Real.norm_of_nonneg hp₀]
        exact add_le_add hRaw' ((mul_le_of_le_one_right hp₀ hR₀).trans hF')
      _ ≤ B * L * G + F * L * G :=
        add_le_add_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hF.le hRL) hG) _
      _ = (B + F) * L * G := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  change ‖U - p • R‖ ≤ b * (2 + D) * L * G * X
  have hBnd : ‖U - p • R‖ ≤ (b * L * G) * min 1 (X ^ 2 + X + D * X) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (by simpa only [mul_one] using hWeak) (hStrong.trans ?_)
    gcongr
    linarith
  refine hBnd.trans ((mul_le_mul_of_nonneg_left
    (para_parametrix_min_le hX (mul_nonneg hD.le hX)) (by positivity)).trans_eq ?_)
  ring

end SingleLeg

section RealizedLeg

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (#106). The actual Duhamel leg in the bare covariance has the
curvature-free terminal-gradient comparison on the common chart. -/
theorem exists_paraDuhamelLeg_near_le (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {C₀ ϰ T₀ s t : ℝ}, (hAd : I.Admissible C₀ ϰ T₀) → 0 ≤ C₀ → T₀ ≤ 1 →
        kappaOf ϰ ∈ Icc 0 (1 / 2) → (hs : 0 < s) → s < t → t ≤ I.T →
        ∀ (i : Fin 2) (y : Cell) (x : Torus2), dist x (torusProj y) < 1 / 20 →
          let hB := hAd.2.2.2.2.1.1.2.1.1.continuousOn.mono
            (prod_mono (show Icc s I.T ⊆ Ioc 0 I.T from fun _ h =>
              ⟨hs.trans_le h.1, h.2⟩) Subset.rfl)
          let τ := t - s
          let β := 1 / 2 - kappaOf ϰ
          let R := transportAlongRay (yAct S) (yAct_bracket_and_skew S).2 hB
            y τ (centredCellLift y x - y) 1
          ‖covDTerminalKernel (kernelConnection (yAct S) (I.B t) i) i
              (yKernel I.p' I.p s (torusProj y) t) x -
              torusPartial i (torusHeatKernel τ) (x - torusProj y) • R‖ ≤
            C * I.T ^ (-deltaLossOf ϰ) * paraGaussian (1 / 64) τ 1 x (torusProj y) *
              (I.T ^ (-β) * s ^ (-kappaOf ϰ) * Real.sqrt τ) := by
  obtain ⟨C, hC, h⟩ := exists_para_scalarTerminalGradient_near_le S (yAct S)
    (yAct_bracket_and_skew S).2 (yAct_bracket_and_skew S).1
  refine ⟨C, hC, ?_⟩
  intro χ Ω _ I C₀ ϰ T₀ s t hAd hC₀ hT₀ hκ hs hst ht i y x hx
  apply h I hAd hC₀ hT₀ hκ hs hst ht _ i y x hx
  exact isCovHeatKernel_yKernel S
    (differentiable_slice_of_isYMFlowOn S hAd.2.2.2.2.1.1.2.1)
    hAd.2.2.2.2.2.2.2.1 hAd.2.2.2.2.2.2.2.2

private theorem para_terminalKernel_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Q P C : Torus2 → E →L[ℝ] E}
    (hQ : Differentiable ℝ (Q ∘ torusProj)) (hP : Differentiable ℝ (P ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    covDTerminalKernel C i (fun z => Q z - P z) x =
      covDTerminalKernel C i Q x - covDTerminalKernel C i P x := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have hdiff : Differentiable ℝ ((fun z => Q z - P z) ∘ torusProj) := hQ.sub hP
  simp only [covDTerminalKernel, torusPartial_torusProj (hdiff ξ),
    torusPartial_torusProj (hQ ξ), torusPartial_torusProj (hP ξ),
    ContinuousLinearMap.comp_sub]
  change fderiv ℝ (fun w => Q (torusProj w) - P (torusProj w)) ξ (Pi.single i 1) + _ = _
  have hFD := fderiv_fun_sub (hQ ξ) (hP ξ)
  change fderiv ℝ (fun w => Q (torusProj w) - P (torusProj w)) ξ = _ at hFD
  rw [hFD, sub_apply]
  abel

/-- Internal (#106). The curvature potential contributes a short-lag gain to
the difference of the actual terminal connection gradients. -/
theorem exists_paraCurvatureGradient_sub_le (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → T₀ ≤ 1 → kappaOf ϰ ∈ Icc 0 (1 / 2) →
        0 < s → s < t → t ≤ I.T →
        ∀ (i : Fin 2) (x y : Torus2),
          let C := kernelConnection (oneFormAct S.bracket) (I.B t) i
          let τ := t - s
          let β := 1 / 2 - kappaOf ϰ
          ‖covDTerminalKernel C i (I.q s y t) x -
              covDTerminalKernel C i (I.p' s y t) x‖ ≤
            D * I.T ^ (-deltaLossOf ϰ) * paraGaussian c τ 1 x y *
              (I.T ^ (-β) * τ ^ β) := by
  obtain ⟨c, hc, h⟩ := exists_eventually_norm_terminal_curvatureKernelDifference_word_le_gaussian
    S S.bracket S.bracket_act S.inner_bracket_left
  obtain ⟨A, hA, hShort⟩ := para_short_curvatureNorm_le S
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with C₀ h hC₀
  obtain ⟨D, hD, hD'⟩ := h 1 (Or.inl rfl)
  refine ⟨2 * D * A, by positivity, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hI hT₀ hκ hs hst ht i x y C τ β
  let P := para_curvatureSize I ϰ
  let F := fun r => curvature S (I.B r)
  let γ := I.T ^ (-deltaLossOf ϰ)
  let u := I.T ^ (-β) * τ ^ β
  let g := paraGaussian c τ 1 x y
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτ₁ := (sub_le_self t hs.le).trans (ht.trans (hI.2.2.1.2.trans hT₀))
  have hFlow := hI.2.2.2.2.1.1.2.1
  have hq := hI.2.2.2.2.2.2.1
  have hp := hI.2.2.2.2.2.2.2.1
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hFlow
  have hRow : I.p' s y t = fun z => oneFormHeatKernel (q₀ s y t z) :=
    funext (eq_oneFormHeatKernel_of_isCovHeatKernel_oneFormAct S.bracket S.inner_bracket_left
      hFlow.1 hq₀ hp hs hst ht y)
  have hπ : ∃ η : Cell, torusProj η = y := torusProj_surjective y
  obtain ⟨η, hη⟩ := hπ
  let H (ξ : Cell) := (s, η, t, ξ)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (I.q s y t ∘ torusProj) := by
    rw [← hη]
    exact hq.1.comp_contDiff hH (fun _ => ⟨hs, hst, ht⟩)
  have hP' : ContDiff ℝ (⊤ : ℕ∞) (I.p' s y t ∘ torusProj) := by
    rw [← hη]
    exact hp.1.comp_contDiff hH (fun _ => ⟨hs, hst, ht⟩)
  have hG := hD' hs hst ht hτ₁ hFlow hq₀ hq y x [i] rfl
  dsimp only at hG
  have hDifference : (fun z => I.q s y t z - oneFormHeatKernel (q₀ s y t z)) =
      (fun z => I.q s y t z - I.p' s y t z) := by
    funext z
    exact congrArg (fun v => I.q s y t z - v) (congrFun hRow z).symm
  rw [hDifference, pow_zero, para_gaussian_eq_sqrt hτ 1] at hG
  change ENNReal.ofReal ‖covDTerminalKernel C i (fun z => I.q s y t z - I.p' s y t z) x‖ ≤
    _ at hG
  rw [para_terminalKernel_sub (hQ.differentiable (by simp)) (hP'.differentiable (by simp))] at hG
  have hShort' := hShort I hI hC₀ hκ hs.le hst ht
  obtain ⟨_, hP₀, _, hLoss⟩ := para_admissible_curvatureSize I hC₀ hI
  have hu : 0 ≤ u := mul_nonneg (Real.rpow_nonneg hI.2.2.1.1.le _) (Real.rpow_nonneg hτ.le _)
  have hg : 0 ≤ g := mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)
  have hγ : 0 ≤ γ := Real.rpow_nonneg hI.2.2.1.1.le _
  have hCurv : curvNorm S I.B F s t 1 ≤ ENNReal.ofReal (A * u) * P :=
    hShort'.trans_eq (by
      have he : A * τ ^ β * (I.T ^ (-β) * P.toReal) = (A * u) * P.toReal := by
        dsimp only [u]
        ring
      rw [he, ENNReal.ofReal_mul (mul_nonneg hA.le hu), ENNReal.ofReal_toReal hP₀])
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2 * D * A * γ * g * u)).mp
  refine hG.trans ?_
  calc
    _ ≤ ENNReal.ofReal D * gronwallFactor C₀ F s t * (ENNReal.ofReal (A * u) * P) *
        (1 + 1) * ENNReal.ofReal g := by gcongr
    _ = (gronwallFactor C₀ F s t * P ^ (1 : ℕ)) *
        (ENNReal.ofReal D * ENNReal.ofReal (A * u) * (1 + 1) * ENNReal.ofReal g) := by
      simp only [pow_one]
      ac_rfl
    _ ≤ ENNReal.ofReal γ *
        (ENNReal.ofReal D * ENNReal.ofReal (A * u) * (1 + 1) * ENNReal.ofReal g) :=
      mul_le_mul_left (hLoss s t hs.le ht 1 (by decide)) _
    _ = _ := by
      have hR : ENNReal.ofReal (2 * D * A * γ * g * u) =
          2 * ENNReal.ofReal D * (ENNReal.ofReal A * ENNReal.ofReal u) *
            ENNReal.ofReal g * ENNReal.ofReal γ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        ac_rfl
      rw [hR, ENNReal.ofReal_mul hA.le, one_add_one_eq_two]
      ac_rfl

/-- Internal (#106). The short-slab curvature mass controls the difference
of the actual connection value rows. -/
theorem exists_paraCurvatureValue_sub_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → T₀ ≤ 1 → kappaOf ϰ ∈ Icc 0 (1 / 2) →
        0 < s → s < t → t ≤ I.T →
        ∀ x y : Torus2,
          let τ := t - s
          let β := 1 / 2 - kappaOf ϰ
          ‖I.q s y t x - I.p' s y t x‖ ≤
            D * I.T ^ (-deltaLossOf ϰ) * paraGaussian (1 / 8) τ 0 x y *
              (I.T ^ (-β) * τ ^ β) := by
  obtain ⟨C, hC, hCut⟩ := exists_shortLag_twoFormL1Linf_le_internal S
  obtain ⟨H, hH, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let a := 2 * ‖S.bracket.toContinuousBilinearMap‖
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  filter_upwards [eventually_ge_atTop a] with C₀ hC₀
  refine ⟨H * (C * (1 + a)), by positivity, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hI hT₀ hκ hs hst ht x y τ β
  let F := fun r => curvature S (I.B r)
  let γ := I.T ^ (-deltaLossOf ϰ)
  let K := C * (1 + a)
  let u := I.T ^ (-β) * τ ^ β
  let g := paraGaussian (1 / 8) τ 0 x y
  let J := ∫ r in s..t, curvatureKernelPotentialSup S S.bracket I.B r
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτ₁ := (sub_le_self t hs.le).trans (ht.trans (hI.2.2.1.2.trans hT₀))
  have hFlow := hI.2.2.2.2.1.1.2.1
  have hT := hI.2.2.1.1
  have hq := hI.2.2.2.2.2.2.1
  have hp := hI.2.2.2.2.2.2.2.1
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := exists_isCovHeatKernel_bracket_and_unique_on S hFlow
  have hP := eq_oneFormHeatKernel_of_isCovHeatKernel_oneFormAct S.bracket
    S.inner_bracket_left hFlow.1 hq₀ hp hs hst ht y x
  have hDiff := norm_isCovHeatKernelCurv_sub_oneFormHeatKernel_le S S.bracket S.inner_bracket_left
    hs hst ht hFlow hq₀ hq y x
  rw [← hP] at hDiff
  have hα : roughDataWeightOf ϰ ∈ Icc 0 1 := by
    rw [roughDataWeightOf]
    exact ⟨by linarith [hκ.1], by linarith [hκ.2]⟩
  have hJ := shortLag_curvaturePotential_loss_le_internal S hC hC₀ hs hst ht
    (hCut hs.le hst ht hα hFlow)
  have hβ : (1 - roughDataWeightOf ϰ) / 2 = β := by rw [roughDataWeightOf]; dsimp [β]; ring
  rw [hβ] at hJ
  have hJ' : J * Real.exp J ≤ K * γ * u := by
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hu : 0 ≤ u := mul_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hτ.le _)
    have hγ : 0 ≤ γ := Real.rpow_nonneg hT.le _
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hK hγ) hu)).mp
    refine hJ.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl le_rfl)
      hI.2.2.2.2.2.1) le_rfl).trans_eq ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hK hγ), ENNReal.ofReal_mul hK,
      show ENNReal.ofReal u = ENNReal.ofReal (I.T ^ (-β)) * ENNReal.ofReal (τ ^ β) from
        ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
    change ENNReal.ofReal K * ENNReal.ofReal (I.T ^ (-β)) * ENNReal.ofReal γ *
      ENNReal.ofReal (τ ^ β) = _
    ac_rfl
  have hg : torusHeatKernel τ (x - y) ≤ H * g := by
    refine (hFlat hτ hτ₁ (x - y)).trans_eq ?_
    have hdist : ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
    rw [hdist, show g = paraGaussian (1 / 8) τ 0 x y from rfl, paraGaussian]
    have he : -dist x y ^ 2 / (8 * τ) = -((1 / 8 : ℝ) * dist x y ^ 2 / τ) := by field_simp
    rw [he]
    norm_num only [Nat.cast_zero, zero_add, show - (2 : ℝ) / 2 = -1 by norm_num,
      Real.rpow_neg_one]
    ring
  have hJ₀ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall hst.le fun r =>
    Real.iSup_nonneg fun z => norm_nonneg (curvatureHeatPotential S S.bracket (I.B r) z)
  exact hDiff.trans ((mul_le_mul hJ' hg (torusHeatKernel_pos hτ _).le (by positivity)).trans_eq
    (by ring))

end RealizedLeg

section Components

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V

private theorem para_partial_clm {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →L[ℝ] B) {f : Torus2 → A} (hf : Differentiable ℝ (f ∘ torusProj))
    (i : Fin 2) (x : Torus2) :
    torusPartial i (fun z => L (f z)) x = L (torusPartial i f x) := by
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have h := L.hasFDerivAt.comp ξ (hf ξ).hasFDerivAt
  change HasFDerivAt ((fun z => L (f z)) ∘ torusProj) _ ξ at h
  rw [torusPartial_torusProj h.differentiableAt, torusPartial_torusProj (hf ξ), h.fderiv]
  rfl

/-- Internal (#106). The derivative of the actual block-diagonal heat kernel
is the direct sum of the two differentiated component kernels. -/
theorem para_covDTerminal_yEndSum (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {K : Torus2 → Conn →L[ℝ] Conn}
    {P : Torus2 → V →L[ℝ] V} (hK : ContDiff ℝ 1 (K ∘ torusProj))
    (hP : ContDiff ℝ 1 (P ∘ torusProj)) (i : Fin 2) (x : Torus2) :
    covDTerminalKernel (kernelConnection (yAct S) A i) i (fun z => yEndSum (K z) (P z)) x =
      yEndSum (covDTerminalKernel (kernelConnection (oneFormAct S.bracket) A i) i K x)
        (covDTerminalKernel (kernelConnection (higgsAct S) A i) i P x) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ Conn V
  let P₁ := (ContinuousLinearMap.fst ℝ Conn V).comp e.toContinuousLinearMap
  let P₂ := (ContinuousLinearMap.snd ℝ Conn V).comp e.toContinuousLinearMap
  let L : Conn →L[ℝ] Y := yInl
  let R : V →L[ℝ] Y := yInr
  let F (z : Torus2) := yEndSum (K z) (P z)
  have hF : ContDiff ℝ 1 (F ∘ torusProj) := by
    have hEq : F ∘ torusProj = fun ξ =>
        L.comp ((K (torusProj ξ)).comp P₁) + R.comp ((P (torusProj ξ)).comp P₂) := by
      funext ξ
      ext u : 1
      apply WithLp.ofLp_injective 2
      change (K (torusProj ξ) u.fst, P (torusProj ξ) u.snd) =
        (K (torusProj ξ) u.fst + 0, 0 + P (torusProj ξ) u.snd)
      rw [add_zero, zero_add]
    rw [hEq]
    exact (contDiff_const.clm_comp (hK.clm_comp contDiff_const)).add
      (contDiff_const.clm_comp (hP.clm_comp contDiff_const))
  apply ContinuousLinearMap.ext
  intro u
  rw [covDTerminalKernel_apply _ hF]
  let f (z : Torus2) := F z u
  have hf : Differentiable ℝ (f ∘ torusProj) := by
    let L : (Y →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y u
    change Differentiable ℝ (L ∘ (F ∘ torusProj))
    intro ξ
    exact (L.hasFDerivAt.comp ξ ((hF.differentiable (by simp)) ξ).hasFDerivAt).differentiableAt
  have h₁ : torusPartial i (fun z => K z u.fst) x = (torusPartial i f x).fst :=
    para_partial_clm P₁ hf i x
  have h₂ : torusPartial i (fun z => P z u.snd) x = (torusPartial i f x).snd :=
    para_partial_clm P₂ hf i x
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (torusPartial i f x).fst + _ =
      covDTerminalKernel (kernelConnection (oneFormAct S.bracket) A i) i K x u.fst
    rw [covDTerminalKernel_apply _ hK, h₁]
    rfl
  · change (torusPartial i f x).snd + _ =
      covDTerminalKernel (kernelConnection (higgsAct S) A i) i P x u.snd
    rw [covDTerminalKernel_apply _ hP, h₂]
    rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem para_yEndSum_norm_sub_le (A A' : Conn →L[ℝ] Conn) (P : V →L[ℝ] V) :
    ‖yEndSum A P - yEndSum A' P‖ ≤ ‖A - A'‖ := by
  have h : yEndSum A P - yEndSum A' P = yEndSum (A - A') (0 : V →L[ℝ] V) := by
    ext u : 1
    change WithLp.toLp 2 (A u.fst, P u.snd) - WithLp.toLp 2 (A' u.fst, P u.snd) =
      WithLp.toLp 2 ((A - A') u.fst, (0 : V))
    simp only [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, sub_apply]
  rw [h]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A - A')) fun z => ?_
  have hz : ‖z.fst‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2 z]
    exact le_add_of_nonneg_right (sq_nonneg _)
  calc
    ‖yEndSum (A - A') (0 : V →L[ℝ] V) z‖ = ‖(A - A') z.fst‖ := by
      apply le_antisymm <;>
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      all_goals
        rw [show yEndSum (A - A') (0 : V →L[ℝ] V) z =
          WithLp.toLp 2 ((A - A') z.fst, (0 : V)) from rfl,
          WithLp.prod_norm_sq_eq_of_L2]
        simp
    _ ≤ ‖A - A'‖ * ‖z.fst‖ := (A - A').le_opNorm _
    _ ≤ ‖A - A'‖ * ‖z‖ := mul_le_mul_of_nonneg_left hz (norm_nonneg (A - A'))

/-- Internal (#106). The short-lag value correction in the actual noise space. -/
theorem exists_paraNoiseValue_sub_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → T₀ ≤ 1 → kappaOf ϰ ∈ Icc 0 (1 / 2) →
        0 < s → s < t → t ≤ I.T →
        ∀ x y : Torus2,
          let τ := t - s
          let β := 1 / 2 - kappaOf ϰ
          ‖yKernel I.q I.p s y t x - yKernel I.p' I.p s y t x‖ ≤
            D * I.T ^ (-deltaLossOf ϰ) * paraGaussian (1 / 8) τ 0 x y *
              (I.T ^ (-β) * τ ^ β) := by
  filter_upwards [exists_paraCurvatureValue_sub_le S] with C₀ hC
  obtain ⟨D, hD, h⟩ := hC
  refine ⟨D, hD, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hI hT₀ hκ hs hst ht x y
  change ‖yEndSum (I.q s y t x) (I.p s y t x) - yEndSum (I.p' s y t x) (I.p s y t x)‖ ≤ _
  exact (para_yEndSum_norm_sub_le _ _ _).trans (h I hI hT₀ hκ hs hst ht x y)

/-- Internal (#106). The short-lag derivative correction in the actual noise space. -/
theorem exists_paraNoiseGradient_sub_le (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → T₀ ≤ 1 → kappaOf ϰ ∈ Icc 0 (1 / 2) →
        0 < s → s < t → t ≤ I.T →
        ∀ (i : Fin 2) (x y : Torus2),
          let C := kernelConnection (yAct S) (I.B t) i
          let τ := t - s
          let β := 1 / 2 - kappaOf ϰ
          ‖covDTerminalKernel C i (yKernel I.q I.p s y t) x -
              covDTerminalKernel C i (yKernel I.p' I.p s y t) x‖ ≤
            D * I.T ^ (-deltaLossOf ϰ) * paraGaussian c τ 1 x y *
              (I.T ^ (-β) * τ ^ β) := by
  obtain ⟨c, hc, h⟩ := exists_paraCurvatureGradient_sub_le S
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with C₀ hC
  obtain ⟨D, hD, h⟩ := hC
  refine ⟨D, hD, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hI hT₀ hκ hs hst ht i x y C τ β
  obtain ⟨η, hη⟩ := torusProj_surjective y
  let F : Cell → _ := fun ξ => (s, η, t, ξ)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hq : ContDiff ℝ 1 (I.q s y t ∘ torusProj) := by
    rw [← hη]
    exact (hI.2.2.2.2.2.2.1.1.comp_contDiff hF (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hp' : ContDiff ℝ 1 (I.p' s y t ∘ torusProj) := by
    rw [← hη]
    exact (hI.2.2.2.2.2.2.2.1.1.comp_contDiff hF (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  have hp : ContDiff ℝ 1 (I.p s y t ∘ torusProj) := by
    rw [← hη]
    exact (hI.2.2.2.2.2.2.2.2.1.comp_contDiff hF (fun _ => ⟨hs, hst, ht⟩)).of_le (by simp)
  change ‖covDTerminalKernel C i (fun z => yEndSum (I.q s y t z) (I.p s y t z)) x -
    covDTerminalKernel C i (fun z => yEndSum (I.p' s y t z) (I.p s y t z)) x‖ ≤ _
  rw [para_covDTerminal_yEndSum S _ hq hp, para_covDTerminal_yEndSum S _ hp' hp]
  exact (para_yEndSum_norm_sub_le _ _ _).trans (h I hI hT₀ hκ hs hst ht i x y)

private theorem para_scalarNoiseKernel {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) : IsCovHeatKernel (yAct S) I.T I.B (yKernel I.p' I.p) :=
  isCovHeatKernel_yKernel S
    (differentiable_slice_of_isYMFlowOn S hI.2.2.2.2.1.1.2.1)
    hI.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2

private theorem para_combineLeg {E : Type*} [NormedAddCommGroup E]
    {x y z : E} {A B g X U : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : 0 ≤ g) (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hxy : ‖x - y‖ ≤ A * g * U) (hyz : ‖y - z‖ ≤ B * g * X) :
    ‖x - z‖ ≤ (A + B) * g * (X + U) := by
  have h₁ := mul_nonneg (mul_nonneg hA hg) hX
  have h₂ := mul_nonneg (mul_nonneg hB hg) hU
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hxy hyz).trans (by linarith only [h₁, h₂]))

/-- Internal (#106). The actual curved value leg is approximated by flat
heat and ray transport, keeping the short-lag gain of its potential correction. -/
theorem exists_paraNoiseValue_near_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, (hAd : I.Admissible C₀ ϰ T₀) → T₀ ≤ 1 →
        kappaOf ϰ ∈ Icc 0 (1 / 2) → (hs : 0 < s) → s < t → t ≤ I.T →
        ∀ (y : Cell) (x : Torus2), dist x (torusProj y) < 1 / 20 →
          let hB := hAd.2.2.2.2.1.1.2.1.1.continuousOn.mono
            (prod_mono (show Icc s I.T ⊆ Ioc 0 I.T from fun _ h =>
              ⟨hs.trans_le h.1, h.2⟩) Subset.rfl)
          let τ := t - s
          let κ := kappaOf ϰ
          let β := 1 / 2 - κ
          let R := transportAlongRay (yAct S) (yAct_bracket_and_skew S).2 hB
            y τ (centredCellLift y x - y) 1
          ‖yKernel I.q I.p s (torusProj y) t x -
              torusHeatKernel τ (x - torusProj y) • R‖ ≤
            D * I.T ^ (-deltaLossOf ϰ) * paraGaussian (1 / 64) τ 0 x (torusProj y) *
              (I.T ^ (-β) * s ^ (-κ) * Real.sqrt τ + I.T ^ (-β) * τ ^ β) := by
  obtain ⟨B, hB, hBase⟩ := exists_para_scalarValue_near_le S (yAct S)
    (yAct_bracket_and_skew S).2 (yAct_bracket_and_skew S).1
  filter_upwards [exists_paraNoiseValue_sub_le S, eventually_ge_atTop (0 : ℝ)] with C₀ hC hC₀
  obtain ⟨A, hA, hSub⟩ := hC
  refine ⟨A + B, by positivity, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hI hT₀ hκ hs hst ht y x hNear hFlow τ κ β R
  have hτ : 0 < τ := sub_pos.mpr hst
  have hSub' := hSub I hI hT₀ hκ hs hst ht x (torusProj y)
  have hBase' := hBase I hI hC₀ hT₀ hκ hs hst ht (para_scalarNoiseKernel I hI) y x hNear
  dsimp only at hSub' hBase'
  have hG := para_gaussian_mono_rate (by norm_num : (1 / 64 : ℝ) ≤ 1 / 8) hτ 0 x (torusProj y)
  have hT := hI.2.2.1.1
  let g := I.T ^ (-deltaLossOf ϰ) * paraGaussian (1 / 64) τ 0 x (torusProj y)
  have hg : 0 ≤ g := by unfold g paraGaussian; positivity
  have hX : 0 ≤ I.T ^ (-β) * s ^ (-κ) * Real.sqrt τ := by positivity
  have hU : 0 ≤ I.T ^ (-β) * τ ^ β := by positivity
  have hSub'' := hSub'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hG (mul_nonneg hA.le (Real.rpow_nonneg hT.le _))) hU)
  have h := para_combineLeg (E := Y →L[ℝ] Y) hA.le hB.le hg hX hU
    (by simpa only [g, κ, β, τ, ← mul_assoc] using hSub'')
    (by simpa only [g, ← mul_assoc] using hBase')
  simpa only [g, ← mul_assoc] using h

/-- Internal (#106). The actual curved gradient leg is approximated by the
flat gradient and ray transport in the same Gaussian envelope. -/
theorem exists_paraNoiseGradient_near_le (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ C₀ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
        {ϰ T₀ s t : ℝ}, (hAd : I.Admissible C₀ ϰ T₀) → T₀ ≤ 1 →
        kappaOf ϰ ∈ Icc 0 (1 / 2) → (hs : 0 < s) → s < t → t ≤ I.T →
        ∀ (i : Fin 2) (y : Cell) (x : Torus2), dist x (torusProj y) < 1 / 20 →
          let hB := hAd.2.2.2.2.1.1.2.1.1.continuousOn.mono
            (prod_mono (show Icc s I.T ⊆ Ioc 0 I.T from fun _ h =>
              ⟨hs.trans_le h.1, h.2⟩) Subset.rfl)
          let τ := t - s
          let κ := kappaOf ϰ
          let β := 1 / 2 - κ
          let R := transportAlongRay (yAct S) (yAct_bracket_and_skew S).2 hB
            y τ (centredCellLift y x - y) 1
          ‖covDTerminalKernel (kernelConnection (yAct S) (I.B t) i) i
              (yKernel I.q I.p s (torusProj y) t) x -
              torusPartial i (torusHeatKernel τ) (x - torusProj y) • R‖ ≤
            D * I.T ^ (-deltaLossOf ϰ) * paraGaussian c τ 1 x (torusProj y) *
              (I.T ^ (-β) * s ^ (-κ) * Real.sqrt τ + I.T ^ (-β) * τ ^ β) := by
  obtain ⟨d, hd, h⟩ := exists_paraNoiseGradient_sub_le S
  obtain ⟨B, hB, hBase⟩ := exists_paraDuhamelLeg_near_le S
  let c := min d (1 / 64 : ℝ)
  refine ⟨c, lt_min hd (by norm_num), ?_⟩
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with C₀ hC hC₀
  obtain ⟨A, hA, hSub⟩ := hC
  refine ⟨A + B, by positivity, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hI hT₀ hκ hs hst ht i y x hNear hFlow τ κ β R
  have hτ : 0 < τ := sub_pos.mpr hst
  have hSub' := hSub I hI hT₀ hκ hs hst ht i x (torusProj y)
  have hBase' := hBase I hI hC₀ hT₀ hκ hs hst ht i y x hNear
  dsimp only at hSub' hBase'
  have hT := hI.2.2.1.1
  let g := I.T ^ (-deltaLossOf ϰ) * paraGaussian c τ 1 x (torusProj y)
  have hg : 0 ≤ g := by unfold g paraGaussian; positivity
  have hX : 0 ≤ I.T ^ (-β) * s ^ (-κ) * Real.sqrt τ := by positivity
  have hU : 0 ≤ I.T ^ (-β) * τ ^ β := by positivity
  have hSub'' := hSub'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (para_gaussian_mono_rate (min_le_left d (1 / 64)) hτ 1 x (torusProj y))
      (mul_nonneg hA.le (Real.rpow_nonneg hT.le _))) hU)
  have hBase'' := hBase'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (para_gaussian_mono_rate (min_le_right d (1 / 64)) hτ 1 x (torusProj y))
      (mul_nonneg hB.le (Real.rpow_nonneg hT.le _))) hX)
  have h' := para_combineLeg hA.le hB.le hg hX hU
    (by simpa only [g, ← mul_assoc] using hSub'')
    (by simpa only [g, ← mul_assoc] using hBase'')
  simpa only [g, ← mul_assoc] using h'

/-- Internal (#106). Global order-zero and order-one Gaussian bounds for both
noise kernels used in the bare row, with one admissible loss per kernel. -/
theorem exists_paraNoiseRows_le_gaussian (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 64 ∧
      ∀ᶠ C₀ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
        ∀ {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω)
          {ϰ T₀ s t : ℝ}, I.Admissible C₀ ϰ T₀ → T₀ ≤ 1 → kappaOf ϰ ∈ Icc 0 (1 / 2) →
          0 < s → s < t → t ≤ I.T →
          ∀ (w : List (Fin 2)), w.length ≤ 1 → ∀ x y : Torus2,
            let M := D * I.T ^ (-deltaLossOf ϰ) * paraGaussian c (t - s) w.length x y
            ‖covariantDerivativeKernelWord (yAct S) (I.B t) (yKernel I.p' I.p s y t) w x‖ ≤ M ∧
              ‖covariantDerivativeKernelWord (yAct S) (I.B t) (yKernel I.q I.p s y t) w x‖ ≤ M := by
  obtain ⟨d, hd, hGradient⟩ := exists_paraNoiseGradient_sub_le S
  obtain ⟨B, hB, hBase⟩ := para_scalarRawGaussian S (yAct S)
    (yAct_bracket_and_skew S).1 (yAct_bracket_and_skew S).2
  let c := min d (1 / 64 : ℝ)
  refine ⟨c, lt_min hd (by norm_num), min_le_right _ _, ?_⟩
  filter_upwards [hGradient, exists_paraNoiseValue_sub_le S, eventually_ge_atTop (0 : ℝ)]
    with C₀ h₁ h₀ hC₀
  obtain ⟨A₁, hA₁, hGrad⟩ := h₁
  obtain ⟨A₀, hA₀, hValue⟩ := h₀
  let A := max A₀ A₁
  have hA : 0 < A := hA₀.trans_le (le_max_left _ _)
  refine ⟨A + B, by positivity, ?_⟩
  intro χ Ω _ I ϰ T₀ s t hI hT₀ hκ hs hst ht w hw x y M
  let τ := t - s
  let β := 1 / 2 - kappaOf ϰ
  let L := I.T ^ (-deltaLossOf ϰ)
  let G := paraGaussian c τ w.length x y
  let U := I.T ^ (-β) * τ ^ β
  have hT := hI.2.2.1.1
  have hτ : 0 < τ := sub_pos.mpr hst
  have hτT : τ ≤ I.T := by dsimp [τ]; linarith
  have hβ : 0 ≤ β := sub_nonneg.mpr hκ.2
  have hU : U ≤ 1 := by
    calc
      _ ≤ I.T ^ (-β) * I.T ^ β := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hτ.le hτT hβ) (Real.rpow_nonneg hT.le _)
      _ = 1 := by rw [← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero]
  have hU₀ : 0 ≤ U := by positivity
  have hG : 0 ≤ G := by unfold G paraGaussian; positivity
  let P := covariantDerivativeKernelWord (yAct S) (I.B t) (yKernel I.p' I.p s y t) w x
  let Q := covariantDerivativeKernelWord (yAct S) (I.B t) (yKernel I.q I.p s y t) w x
  have hP : ‖P‖ ≤ B * L * G := by
    refine (hBase I hI hC₀ hT₀ hs hst ht (para_scalarNoiseKernel I hI) w hw x y).trans ?_
    exact mul_le_mul_of_nonneg_left (para_gaussian_mono_rate
      ((min_le_right d (1 / 64)).trans (by norm_num)) hτ w.length x y) (by positivity)
  have hScale {a r : ℝ} (ha : a ≤ A) (hr : c ≤ r) :
      a * L * paraGaussian r τ w.length x y * U ≤ A * L * G := by
    have h₀ : 0 ≤ paraGaussian r τ w.length x y := by unfold paraGaussian; positivity
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity))
        (para_gaussian_mono_rate hr hτ w.length x y) h₀ (by positivity)) hU₀).trans
      (mul_le_of_le_one_right (by positivity) hU)
  have hQP : ‖Q - P‖ ≤ A * L * G := by
    rcases w with _ | ⟨j, w⟩
    · exact (hValue I hI hT₀ hκ hs hst ht x y).trans
        (hScale (le_max_left _ _) ((min_le_right d (1 / 64)).trans (by norm_num)))
    · have hw₀ : w.length = 0 := by simpa using hw
      obtain rfl := List.length_eq_zero_iff.mp hw₀
      exact (hGrad I hI hT₀ hκ hs hst ht j x y).trans
        (hScale (le_max_right _ _) (min_le_left _ _))
  change ‖P‖ ≤ (A + B) * L * G ∧ ‖Q‖ ≤ (A + B) * L * G
  rw [add_mul, add_mul]
  exact ⟨hP.trans (le_add_of_nonneg_left (by positivity)),
    (norm_le_insert' Q P).trans ((add_le_add hP hQP).trans_eq (add_comm _ _))⟩

/-- Internal (#106). The three order-zero and order-one noise rows to which
the pointwise Gaussian bounds apply. -/
theorem paraBareCovarianceRow_eq_noiseRows {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (I : Inputs S χ Ω) {C₀ ϰ T₀ : ℝ}
    (hI : I.Admissible C₀ ϰ T₀) (i l : Fin 2) (t a p : Point)
    (hp : 0 < p.1) (hpa : p.1 < a.1) (hat : a.1 < t.1) (ht : t.1 ≤ I.T) :
    paraBareCovarianceRow I i l t a p =
      paraCovarianceRow
        (covariantDerivativeKernelWord (yAct S) (I.B t.1)
          (yKernel I.p' I.p a.1 a.2 t.1) [i] t.2)
        (yKernel I.q I.p p.1 p.2 a.1 a.2)
        (covariantDerivativeKernelWord (yAct S) (I.B t.1)
          (yKernel I.q I.p p.1 p.2 t.1) [l] t.2) := by
  obtain ⟨η, hη⟩ := torusProj_surjective p.2
  let F : Cell → _ := fun ξ => (p.1, η, t.1, ξ)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hDom : ∀ ξ : Cell, 0 < (F ξ).1 ∧ (F ξ).1 < (F ξ).2.2.1 ∧ (F ξ).2.2.1 ≤ I.T :=
    fun _ => ⟨hp, hpa.trans hat, ht⟩
  have hq : ContDiff ℝ 1 (I.q p.1 p.2 t.1 ∘ torusProj) := by
    rw [← hη]
    exact (hI.2.2.2.2.2.2.1.1.comp_contDiff hF hDom).of_le (by simp)
  have hp₀ : ContDiff ℝ 1 (I.p p.1 p.2 t.1 ∘ torusProj) := by
    rw [← hη]
    exact (hI.2.2.2.2.2.2.2.2.1.comp_contDiff hF hDom).of_le (by simp)
  have hEnd := para_covDTerminal_yEndSum S (I.B t.1) hq hp₀ l t.2
  change paraCovarianceRow _ _ _ = paraCovarianceRow _ _
    (covDTerminalKernel (kernelConnection (yAct S) (I.B t.1) l) l
      (fun x => yEndSum (I.q p.1 p.2 t.1 x) (I.p p.1 p.2 t.1 x)) t.2)
  rw [hEnd]
  rfl

end Components

end YangMillsGlobal.Proofs.CutoffEnhancement

end
