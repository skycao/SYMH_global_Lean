/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Params.DeltaLossOf
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Section5.HiggsAct

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Global.InitialClassHorizon
import YangMillsGlobal.Heat.CovariantKernelExistence
import YangMillsGlobal.Heat.CurvatureKernelWordEvolution
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughCoefficientBounds
import YangMillsGlobal.Heat.RoughPropagation
import YangMillsGlobal.Heat.RoughPropagationUniqueness
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing
import YangMillsGlobal.YMFlow.RoughBackgroundPrescribedHorizon

/-!
# Extension of the restart heat norms along one smooth Yang–Mills flow

The long-horizon part of TeX L7200–7228 uses the same heat propagation on both
horizons. At late terminal times the value at the short midpoint supplies the
restart data for the zeroth and first terminal kernel bounds.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem restartHorizon_weight_ge_one {κ T K : ℝ} (hκ : 0 ≤ κ)
    (hT : 0 < T) (hT₁ : T ≤ 1) (hK : 1 ≤ K) :
    1 ≤ ENNReal.ofReal (K * T ^ (-κ / 2)) := by
  have hp : 1 ≤ T ^ (-κ / 2) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hT hT₁ (show -κ / 2 ≤ 0 by linarith)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hK hp)

private theorem restartHorizon_le_mul {N M W : ℝ≥0∞} (h : N ≤ M) (hW : 1 ≤ W) :
    N ≤ W * M :=
  h.trans (by simpa only [one_mul] using mul_le_mul' hW (le_refl M))

private theorem restartHorizon_ofReal_rpow_mul {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ENNReal.ofReal (t ^ a) * ENNReal.ofReal (t ^ b) = ENNReal.ofReal (t ^ (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht]

private theorem restartHorizon_terminalWeight {κ δ U t : ℝ} {P : ℝ≥0∞}
    (hκ : 0 ≤ κ) (hδ : δ ≤ κ / 2) (hU : U ≤ 1) (ht : 0 < t) (htU : t ≤ U)
    (hP : P ≤ ENNReal.ofReal (U ^ (-δ))) :
    ENNReal.ofReal (t ^ (κ / 2)) * P ≤ 1 := by
  calc
    _ ≤ ENNReal.ofReal (U ^ (κ / 2)) * ENNReal.ofReal (U ^ (-δ)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.le htU (by positivity))) hP
    _ = ENNReal.ofReal (U ^ (κ / 2 + -δ)) :=
      restartHorizon_ofReal_rpow_mul (ht.trans_le htU) _ _
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (ht.le.trans htU) hU (by linarith))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem restartHorizon_midpoint_value
    (D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E) (v : ℝ → Torus2 → E)
    {κ T : ℝ} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 2) (hT : 0 < T) (hT₁ : T ≤ 1) :
    (⨆ y : Torus2, ‖v (T / 2) y‖ₑ) ≤
      ENNReal.ofReal (2 * T ^ (-κ / 2)) * covHolderNormOf D (-κ) T v := by
  let r := T / 2
  have hr : r ∈ Ioc 0 T := ⟨half_pos hT, (half_lt_self hT).le⟩
  have hCap := Real.rpow_le_one hr.1.le (hr.2.trans hT₁) (show 0 ≤ κ / 2 by positivity)
  have hShort : ENNReal.ofReal (r ^ (κ / 2)) * (⨆ y : Torus2, ‖v r y‖ₑ) ≤
      covHolderNormOf D (-κ) T v := by
    unfold covHolderNormOf
    refine le_sup_of_le_left (le_iSup_of_le r (le_iSup_of_le hr ?_))
    rw [neg_neg, min_eq_left hCap]
  have hTwo : (2 : ℝ) ^ (κ / 2) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (show κ / 2 ≤ 1 by linarith)
  have hSplit : T ^ (κ / 2) = (2 : ℝ) ^ (κ / 2) * r ^ (κ / 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.1.le]
    congr 1
    dsimp only [r]
    ring
  have hOne : 1 ≤ ENNReal.ofReal (2 * T ^ (-κ / 2)) * ENNReal.ofReal (r ^ (κ / 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc
      1 = T ^ (-κ / 2) * T ^ (κ / 2) := by
        rw [← Real.rpow_add hT, show -κ / 2 + κ / 2 = 0 by ring, Real.rpow_zero]
      _ ≤ 2 * T ^ (-κ / 2) * r ^ (κ / 2) := by
        rw [hSplit, show 2 * T ^ (-κ / 2) * r ^ (κ / 2) =
          T ^ (-κ / 2) * (2 * r ^ (κ / 2)) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hr.1.le _))
          (Real.rpow_nonneg hT.le _)
  exact (restartHorizon_le_mul le_rfl hOne).trans
    (by rw [mul_assoc]; exact mul_le_mul' le_rfl hShort)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem restartHorizon_normOf_le
    (D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E) (v : ℝ → Torus2 → E)
    {κ δ T U C : ℝ} {P : ℝ≥0∞} (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 2)
    (hδ : δ ≤ κ / 2) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ 1) (hC : 0 ≤ C)
    (hP : P ≤ ENNReal.ofReal (U ^ (-δ)))
    (hValue : ∀ t ∈ Ioc T U, ∀ x,
      ‖v t x‖ₑ ≤ ENNReal.ofReal C * P * (⨆ y : Torus2, ‖v (T / 2) y‖ₑ))
    (hGrad : ∀ t ∈ Ioc T U, ∀ (i : Fin 2) x,
      ENNReal.ofReal (Real.sqrt (t - T / 2)) * ‖D t i (v t) x‖ₑ ≤
        ENNReal.ofReal C * P * (⨆ y : Torus2, ‖v (T / 2) y‖ₑ)) :
    covHolderNormOf D (-κ) U v ≤ ENNReal.ofReal (max 1 (8 * C) * T ^ (-κ / 2)) *
      covHolderNormOf D (-κ) T v := by
  let N := covHolderNormOf D (-κ) T v
  let R := ENNReal.ofReal (max 1 (8 * C) * T ^ (-κ / 2)) * N
  let M := ⨆ y : Torus2, ‖v (T / 2) y‖ₑ
  have hN : N ≤ R := restartHorizon_le_mul le_rfl
    (restartHorizon_weight_ge_one hκ hT (hTU.trans hU) (le_max_left _ _))
  have hM : M ≤ ENNReal.ofReal (2 * T ^ (-κ / 2)) * N :=
    restartHorizon_midpoint_value D v hκ hκ₁ hT (hTU.trans hU)
  have hR : 4 * (ENNReal.ofReal C * M) ≤ R := calc
    _ ≤ 4 * (ENNReal.ofReal C * (ENNReal.ofReal (2 * T ^ (-κ / 2)) * N)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hM)
    _ = ENNReal.ofReal (8 * C * T ^ (-κ / 2)) * N := by
      rw [show 8 * C * T ^ (-κ / 2) = 4 * (C * (2 * T ^ (-κ / 2))) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_mul hC,
        ENNReal.ofReal_ofNat, mul_assoc, mul_assoc]
    _ ≤ R := mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.rpow_nonneg hT.le _))) le_rfl
  have hLateValue (t : ℝ) (ht : t ∈ Ioc T U) (x : Torus2) :
      ENNReal.ofReal (min (t ^ (-(-κ) / 2)) 1) * ‖v t x‖ₑ ≤ ENNReal.ofReal C * M := by
    have ht₀ := hT.trans ht.1
    rw [neg_neg, min_eq_left (Real.rpow_le_one ht₀.le (ht.2.trans hU) (by positivity))]
    calc
      _ ≤ ENNReal.ofReal (t ^ (κ / 2)) * (ENNReal.ofReal C * P * M) :=
        mul_le_mul' le_rfl (hValue t ht x)
      _ = (ENNReal.ofReal (t ^ (κ / 2)) * P) * (ENNReal.ofReal C * M) := by ac_rfl
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul'
          (restartHorizon_terminalWeight hκ hδ hU ht₀ ht.2 hP) (le_refl (ENNReal.ofReal C * M))
  have hLateGrad (t : ℝ) (ht : t ∈ Ioc T U) (i : Fin 2) (x : Torus2) :
      ENNReal.ofReal (min (t ^ ((-(-κ) + 1) / 2)) 1) * ‖D t i (v t) x‖ₑ ≤
        2 * (ENNReal.ofReal C * M) := by
    have ht₀ := hT.trans ht.1
    have hSqrt : Real.sqrt t ≤ 2 * Real.sqrt (t - T / 2) := by
      calc
        Real.sqrt t ≤ Real.sqrt (2 * (t - T / 2)) := Real.sqrt_le_sqrt (by linarith [ht.1])
        _ = Real.sqrt 2 * Real.sqrt (t - T / 2) := Real.sqrt_mul (by norm_num) _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
    have hW : ENNReal.ofReal (min (t ^ ((-(-κ) + 1) / 2)) 1) ≤
        2 * (ENNReal.ofReal (t ^ (κ / 2)) * ENNReal.ofReal (Real.sqrt (t - T / 2))) := by
      rw [neg_neg, show (κ + 1) / 2 = κ / 2 + 1 / 2 by ring, Real.rpow_add ht₀,
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans
        ((mul_le_mul_of_nonneg_left hSqrt (Real.rpow_nonneg ht₀.le _)).trans_eq (by ring)))
    calc
      _ ≤ (2 * (ENNReal.ofReal (t ^ (κ / 2)) *
          ENNReal.ofReal (Real.sqrt (t - T / 2)))) * ‖D t i (v t) x‖ₑ :=
        mul_le_mul' hW le_rfl
      _ = 2 * (ENNReal.ofReal (t ^ (κ / 2)) *
          (ENNReal.ofReal (Real.sqrt (t - T / 2)) * ‖D t i (v t) x‖ₑ)) := by ac_rfl
      _ ≤ 2 * (ENNReal.ofReal (t ^ (κ / 2)) * (ENNReal.ofReal C * P * M)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (hGrad t ht i x))
      _ = (ENNReal.ofReal (t ^ (κ / 2)) * P) * (2 * (ENNReal.ofReal C * M)) := by ac_rfl
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul'
          (restartHorizon_terminalWeight hκ hδ hU ht₀ ht.2 hP)
          (le_refl (2 * (ENNReal.ofReal C * M)))
  unfold covHolderNormOf
  refine max_le (iSup₂_le fun t ht => ?_) (iSup₂_le fun t ht => ?_)
  · by_cases htT : t ≤ T
    · exact (le_sup_of_le_left (le_iSup_of_le t (le_iSup_of_le ⟨ht.1, htT⟩ le_rfl)) :
        _ ≤ N).trans hN
    · rw [ENNReal.mul_iSup]
      exact (iSup_le (hLateValue t ⟨lt_of_not_ge htT, ht.2⟩)).trans
        (restartHorizon_le_mul le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 4) |>.trans hR)
  · by_cases htT : t ≤ T
    · exact (le_sup_of_le_right (le_iSup_of_le t (le_iSup_of_le ⟨ht.1, htT⟩ le_rfl)) :
        _ ≤ N).trans hN
    · rw [Fin.sum_univ_two, mul_add, ENNReal.mul_iSup, ENNReal.mul_iSup]
      refine (add_le_add (iSup_le (hLateGrad t ⟨lt_of_not_ge htT, ht.2⟩ 0))
        (iSup_le (hLateGrad t ⟨lt_of_not_ge htT, ht.2⟩ 1))).trans ?_
      rw [← add_mul, show (2 : ℝ≥0∞) + 2 = 4 by norm_num]
      exact hR

omit [FiniteDimensional ℝ E] in
private theorem restartHorizon_iInf_le
    {L : ℝ → (Torus2 → E) → Torus2 → E}
    (D : ℝ → Fin 2 → (Torus2 → E) → Torus2 → E) {κ T U K : ℝ} {v₀ : TestDual E}
    (hκ : 0 ≤ κ) (hT : 0 < T) (hT₁ : T ≤ 1) (hK : 1 ≤ K)
    (hEx : v₀ ∈ negHolderSpace (-κ) → ∃ v, IsPropagationFrom L κ U v₀ v)
    (hUnique : ∀ v w, IsPropagationFrom L κ T v₀ v → IsPropagationFrom L κ T v₀ w →
      ∀ t ∈ Ioc 0 T, v t = w t)
    (hTU : T ≤ U)
    (hBound : ∀ v, IsPropagationFrom L κ U v₀ v →
      covHolderNormOf D (-κ) U v ≤ ENNReal.ofReal (K * T ^ (-κ / 2)) *
        covHolderNormOf D (-κ) T v) :
    (⨅ v, ⨅ _ : IsPropagationFrom L κ U v₀ v, covHolderNormOf D (-κ) U v) ≤
      ENNReal.ofReal (K * T ^ (-κ / 2)) *
        (⨅ v, ⨅ _ : IsPropagationFrom L κ T v₀ v, covHolderNormOf D (-κ) T v) := by
  let N := ⨅ v, ⨅ _ : IsPropagationFrom L κ T v₀ v, covHolderNormOf D (-κ) T v
  by_cases hTop : N = ⊤
  · change _ ≤ ENNReal.ofReal (K * T ^ (-κ / 2)) * N
    rw [hTop, ENNReal.mul_top (ne_of_gt (zero_lt_one.trans_le
      (restartHorizon_weight_ge_one hκ hT hT₁ hK)))]
    exact le_top
  have hHas : ∃ v, IsPropagationFrom L κ T v₀ v := by
    by_contra! hn
    apply hTop
    refine top_unique (le_iInf fun v => le_iInf fun hv => ?_)
    exact (hn v hv).elim
  obtain ⟨w, hw⟩ := hHas
  obtain ⟨trace, hTrace, hTrace₀, -⟩ := hw.2.1
  have hData : v₀ ∈ negHolderSpace (-κ) := hTrace₀ ▸ hTrace.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨v, hv⟩ := hEx hData
  have hvT := isPropagationFrom_of_horizon_le hTU hv
  have hNorm : covHolderNormOf D (-κ) T v ≤ N := by
    refine le_iInf fun z => le_iInf fun hz => ?_
    exact (covHolderNormOf_congr_Ioc D (-κ) T (hUnique v z hvT hz)).le
  refine le_trans ?_ (mul_le_mul' le_rfl hNorm)
  exact iInf_le_of_le v (iInf_le_of_le hv (hBound v hv))

omit [FiniteDimensional ℝ E] in
private theorem restartHorizon_integralWord_le
    {d c C : ℝ} (hd : 0 < d) (hc : 0 < c) (hC : 0 ≤ C) (j : ℕ) (x : Torus2)
    (K : Torus2 → E →L[ℝ] E) (g : Torus2 → E) (P : ℝ≥0∞)
    (hK : ∀ y, ‖K y‖ₑ ≤ ENNReal.ofReal C * P *
      ENNReal.ofReal (d ^ (-((j : ℝ) + 2) / 2) * Real.exp (-(c * dist x y ^ 2 / d)))) :
    ENNReal.ofReal (d ^ ((j : ℝ) / 2)) * ‖∫ y, K y (g y)‖ₑ ≤
      ENNReal.ofReal (C * (32 * Real.pi / (16 * c))) * P * (⨆ y, ‖g y‖ₑ) := by
  let η (y : Torus2) := Real.exp (-(c * dist x y ^ 2 / d))
  let Q := 32 * Real.pi / (16 * c)
  let M := ENNReal.ofReal C * P * (⨆ y, ‖g y‖ₑ)
  let W := ENNReal.ofReal (d ^ ((j : ℝ) / 2))
  let B := ENNReal.ofReal (d ^ (-((j : ℝ) + 2) / 2))
  have hη : Continuous η := Real.continuous_exp.comp
    (((continuous_const.dist continuous_id).pow 2).const_mul c |>.div_const d |>.neg)
  have hMass : (∫⁻ y, ENNReal.ofReal (η y)) ≤ ENNReal.ofReal (Q * d) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hη.integrable_of_hasCompactSupport (.of_compactSpace _))
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have hEq (y : Torus2) : η y = Real.exp (-dist x y ^ 2 / (16 * (d / (16 * c)))) := by
      dsimp only [η]
      congr 1
      field_simp
    rw [show Q * d = 32 * Real.pi * (d / (16 * c)) by dsimp only [Q]; ring]
    simpa only [hEq] using
      integral_exp_neg_dist_sq_le (div_pos hd (by positivity : 0 < 16 * c)) x
  have hMaj (y : Torus2) : ‖K y (g y)‖ₑ ≤ (M * B) * ENNReal.ofReal (η y) := by
    have hOp : ‖K y (g y)‖ₑ ≤ ‖K y‖ₑ * ‖g y‖ₑ := by
      simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg (K y))] using
        ENNReal.ofReal_le_ofReal ((K y).le_opNorm (g y))
    refine (hOp.trans (mul_le_mul' (hK y) (le_iSup (fun y => ‖g y‖ₑ) y))).trans_eq ?_
    simp only [M, B, η, ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
    ac_rfl
  have hWeight : W * B * ENNReal.ofReal (Q * d) = ENNReal.ofReal Q := by
    dsimp only [W, B]
    rw [restartHorizon_ofReal_rpow_mul hd,
      show (j : ℝ) / 2 + -((j : ℝ) + 2) / 2 = -1 by ring, Real.rpow_neg_one,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
    congr 1
    field_simp
  calc
    _ ≤ W * ∫⁻ y, (M * B) * ENNReal.ofReal (η y) :=
      mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono hMaj))
    _ = M * (W * B * ∫⁻ y, ENNReal.ofReal (η y)) := by
      rw [lintegral_const_mul'' _ (hη.measurable.ennreal_ofReal.aemeasurable)]
      ac_rfl
    _ ≤ M * (W * B * ENNReal.ofReal (Q * d)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hMass)
    _ = _ := by
      rw [hWeight, ENNReal.ofReal_mul hC]
      dsimp only [M, Q]
      ac_rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem restartHorizon_terminalRow_eq
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : ℝ → Torus2 → OneFormVal 𝔤)
    (q : OperatorKernel E) (U r t : ℝ) (y : Torus2) (w : List (Fin 2)) (x : Torus2) :
    mixedKernelRow act A q U (w.map some) [] 0 r y t x =
      covariantDerivativeKernelWord act (A t) (q r y t) w x := by
  change spaceTimeDerivativeWord (kernelTerminalAction act) A U (q r y) (w.map some) t x = _
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [List.map_cons, spaceTimeDerivativeWord, covariantDerivativeKernelWord]
    rw [funext ih]
    rfl

private theorem restartHorizon_word_eq_integral
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {L : ℝ → (Torus2 → E) → Torus2 → E} {κ U r t : ℝ}
    {A : ℝ → Torus2 → OneFormVal 𝔤} {v : ℝ → Torus2 → E} {v₀ : TestDual E}
    (hA : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => A p.1 (torusProj p.2))
      (Ioc 0 U ×ˢ univ))
    (hv : IsPropagationFrom L κ U v₀ v)
    {q : OperatorKernel E} (hq : IsFundamentalSolOn L U q)
    (hr : 0 < r) (hrt : r < t) (htU : t ≤ U)
    (hRep : ∀ x, (∫ y, q r y t x (v r y)) = v t x) (w : List (Fin 2)) (x : Torus2) :
    covariantDerivativeWord act (A t) (v t) w x =
      ∫ y, covariantDerivativeKernelWord act (A t) (q r y t) w x (v r y) := by
  have hAt := contDiff_torusLift_slice (f := A) hA ⟨hr.trans hrt, htU⟩
  have hvr := contDiff_torusLift_slice (f := v) hv.1.1 ⟨hr, hrt.le.trans htU⟩
  have hqLift : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      q r (torusProj p.1) t (torusProj p.2)) :=
    hq.1.comp_contDiff
      (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
      (fun _ => ⟨hr, hrt, htU⟩)
  have hF := hqLift.clm_apply (hvr.comp contDiff_fst)
  rw [← funext hRep, covariantDerivativeWord_integral_of_joint_contDiff act hAt
    (F := fun y z => q r y t z (v r y)) hF w x]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  obtain ⟨ξ, rfl⟩ := torusProj_surjective y
  exact (covariantDerivativeKernelWord_apply_of_contDiff act hAt
    (hqLift.comp (contDiff_const.prodMk contDiff_id)) w x (v r (torusProj ξ))).symm

private theorem restartHorizon_curved_norm_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ K : ℝ, 1 ≤ K ∧
      ∀ {κ δ T U : ℝ}, 0 < κ → κ < 1 / 2 → δ ≤ κ / 2 → 0 < T → T ≤ 1 →
      U ∈ Ioc (0 : ℝ) 1 →
      ∀ {A : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ici 0) A →
      gronwallFactor C₀ (fun s => curvature S (A s)) 0 U *
        (1 + curvNorm S A (fun s => curvature S (A s)) 0 U 1) ≤ ENNReal.ofReal (U ^ (-δ)) →
      ∀ u₀ : TestDual (OneFormVal 𝔤),
        covHolderNormCurv S S.bracket κ (-κ) U A u₀ ≤
          ENNReal.ofReal (K * T ^ (-κ / 2)) * covHolderNormCurv S S.bracket κ (-κ) T A u₀ := by
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian S] with C₀ hGaussian
  obtain ⟨hC₀, c, hc, hGaussian⟩ := hGaussian
  choose C hC hRow using hGaussian
  let D := C 0 + C 1
  let Q := 32 * Real.pi / (16 * c)
  have hD : 0 ≤ D := add_nonneg (hC 0).le (hC 1).le
  have hCD {j : ℕ} (hj : j ≤ 1) : C j ≤ D := by
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact le_add_of_nonneg_right (hC 1).le
    · exact le_add_of_nonneg_left (hC 0).le
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨max 1 (8 * (D * Q)), le_max_left _ _, ?_⟩
  intro κ δ T U hκ hκ' hδ hT hT₁ hU A hA hP u₀
  by_cases hUT : U ≤ T
  · exact restartHorizon_le_mul (covHolderNormCurv_le_of_horizon_le S S.bracket hUT A u₀)
      (restartHorizon_weight_ge_one hκ.le hT hT₁ (le_max_left _ _))
  have hTU := le_of_lt (lt_of_not_ge hUT)
  have hClosed (b : ℝ) : IsYMFlowOn S (Icc 0 b) A := hA.mono fun _ h => h.1
  have hOpen : IsYMFlowOn S (Ioc 0 U) A := (hClosed U).mono Ioc_subset_Icc_self
  let F (s : ℝ) := curvature S (A s)
  let P := gronwallFactor C₀ F 0 U * (1 + curvNorm S A F 0 U 1)
  let L (s : ℝ) := covLapCurv S S.bracket (A s)
  let G (s : ℝ) (i : Fin 2) := covDOneForm S.bracket (A s) i
  change (⨅ v, ⨅ _ : IsPropagationFrom L κ U u₀ v, covHolderNormOf G (-κ) U v) ≤ _
  refine restartHorizon_iInf_le G hκ.le hT hT₁ (le_max_left _ _) ?_ ?_ hTU ?_
  · exact fun hd => (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
      S hκ hκ' hU.1 hU.2 (hClosed U) hd).1
  · intro v w hv hw
    obtain ⟨trace, hTrace, hTrace₀, -⟩ := hv.2.1
    have hd : u₀ ∈ negHolderSpace (-κ) := hTrace₀ ▸ hTrace.1 0 ⟨le_rfl, hT.le⟩
    exact (existsUnique_isCovHeatPropagationCurv_of_isYMFlowOn_Icc
      S hκ hκ' hT hT₁ (hClosed T) hd).2 v w hv hw
  intro v hv
  obtain ⟨q, hq⟩ := (existsUnique_isCovHeatKernelCurv_of_liftedEvolution S hU.1 hOpen).1
  let act := oneFormAct S.bracket
  let r := T / 2
  have hWord (t : ℝ) (ht : t ∈ Ioc T U) (w : List (Fin 2)) (hw : w.length ≤ 1) (x : Torus2) :
      ENNReal.ofReal ((t - r) ^ ((w.length : ℝ) / 2)) *
        ‖covariantDerivativeWord act (A t) (v t) w x‖ₑ ≤
        ENNReal.ofReal (D * Q) * P * (⨆ y : Torus2, ‖v r y‖ₑ) := by
    have hr : 0 < r := half_pos hT
    have hrt : r < t := (half_lt_self hT).trans ht.1
    have hLag : t - r ≤ 1 := (sub_le_self _ hr.le).trans (ht.2.trans hU.2)
    have hRep (x : Torus2) : (∫ y, q r y t x (v r y)) = v t x :=
      (IsCovHeatPropagationCurv.eq_kernelIntegral_of_pos hOpen hq hv hr hrt ht.2 x).symm
    have hI := restartHorizon_word_eq_integral act hOpen.1 hv hq hr hrt ht.2 hRep w x
    rw [hI]
    refine restartHorizon_integralWord_le (sub_pos.mpr hrt) hc hD w.length x _ _ P fun y => ?_
    have h := hRow w.length hOpen hq hr hrt ht.2 hLag w rfl y x
    rw [restartHorizon_terminalRow_eq] at h
    simp only [mixedLagGaussianBound, max_eq_left (Nat.zero_le _), Nat.add_zero,
      Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul] at h
    have hOne : (1 : ℝ≥0∞) ≤ 1 + curvNorm S A F 0 U 1 := le_self_add
    have hOrder : (1 + curvNorm S A F 0 U w.length) ^ w.length ≤
        1 + curvNorm S A F 0 U 1 :=
      (pow_le_pow_left' (add_le_add_right (curvNorm_mono_k S A F 0 U hw) 1) _).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hOne hw)
    refine h.trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hCD hw))
      (gronwallFactor_mono_interval hC₀ F hr.le ht.2)) hOrder |>.trans_eq (mul_assoc _ _ _)
  refine restartHorizon_normOf_le G v hκ.le (by linarith) hδ hT hTU hU.2
    (mul_nonneg hD hQ) hP ?_ ?_
  · intro t ht x
    simpa only [List.length_nil, Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, covariantDerivativeWord] using hWord t ht [] (by simp) x
  · intro t ht i x
    have htU : t ∈ Ioc 0 U := ⟨hT.trans ht.1, ht.2⟩
    have hEq : covariantDerivativeWord act (A t) (v t) [i] = G t i (v t) := by
      funext y
      exact PiLp.ext fun j => covariantDerivativeWord_oneFormAct_apply S.bracket
        (contDiff_torusLift_slice (f := A) hOpen.1 htU)
        (contDiff_torusLift_slice (f := v) hv.1.1 htU) [i] y j
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one, hEq,
      ← Real.sqrt_eq_rpow] using hWord t ht [i] (by simp) x

private theorem restartHorizon_scalar_propagation
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    {κ U : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hU : U ∈ Ioc (0 : ℝ) 1)
    {A : ℝ → Torus2 → OneFormVal 𝔤} (hA : IsYMFlowOn S (Icc 0 U) A)
    {v₀ : TestDual E} (hv₀ : v₀ ∈ negHolderSpace (-κ)) :
    (∃ v, IsCovHeatPropagation act κ U A v₀ v) ∧
      ∀ v w, IsCovHeatPropagation act κ U A v₀ v →
        IsCovHeatPropagation act κ U A v₀ w → EqOn v w (Ioc 0 U) := by
  let a := act.toContinuousBilinearMap
  let D (j : Fin 2) (t : ℝ) := covLapFirstOrder a (A t) j
  let c (t : ℝ) := covLapDivergencePotential a (A t)
  let L (t : ℝ) := covLap act (A t)
  let L' := torusDivergenceHeatOperator D c
  have hSub := prod_mono (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := U))
    (Subset.rfl (s := (univ : Set (Fin 2 → ℝ))))
  have hApos := hA.mono Ioc_subset_Icc_self
  have hD (j : Fin 2) := contDiffOn_covLapFirstOrder_lift a hA.1 j
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 2 → ℝ) => c p.1 (torusProj p.2))
      (Icc 0 U ×ˢ univ) := by
    rw [contDiffOn_infty]
    intro k
    have hd := contDiffOn_covLapZerothOrder_lift a hU.1 (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp hA.1) k.succ)
    have hp (j : Fin 2) := contDiffOn_torusPartial_lift (f := D j) hU.1 (m := (k : ℕ∞ω))
      (by simpa only [Nat.cast_succ] using (contDiffOn_infty.mp (hD j)) k.succ) j
    simpa only [c, covLapDivergencePotential, Fin.sum_univ_two] using hd.sub ((hp 0).add (hp 1))
  obtain ⟨_, N, _, _, hBounds⟩ :=
    exists_uniform_curvature_covDiv_bounds_of_isYMFlowOn_Icc S hU.1 hA
  have hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 U, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (A t) x‖ ≤ C := by
    refine ⟨N, fun t ht x => ?_⟩
    have h := Real.rpow_le_one ht.1.le (ht.2.trans hU.2) (show 0 ≤ (2 + κ) / 2 by linarith)
    refine le_trans ?_ (hBounds t (Ioc_subset_Icc_self ht) x).2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h
      (norm_nonneg (covDivCurvature S (A t) x))
  obtain ⟨C, hC, hBnd⟩ := exists_weighted_covLapDivergenceCoefficients a hκ hU.1 hApos hDF
  have hUnweight {t b m : ℝ} (ht : 0 < t) (h : t ^ b * m ≤ C) : m ≤ C * t ^ (-b) := by
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos ht _),
      mul_comm]
    exact h
  have hND j t (ht : t ∈ Ioc 0 U) (x : Torus2) : ‖D j t x‖ ≤ C * t ^ (-(κ / 2)) :=
    hUnweight ht.1 ((hBnd t ht x).1 j)
  have hNc t (ht : t ∈ Ioc 0 U) (x : Torus2) : ‖c t x‖ ≤ C * t ^ (-κ) :=
    hUnweight ht.1 (hBnd t ht x).2
  have hEq (t : ℝ) (ht : t ∈ Ioc 0 U) (f : Torus2 → E) (hf : ContDiff ℝ 2 (f ∘ torusProj))
      (x : Torus2) : L' t f x = L t f x := by
    have hSlice := contDiff_torusLift_slice (f := A) hApos.1 ht
    have ha : (ContinuousLinearMap.coeLM ℝ).comp a.toLinearMap = act := by
      ext X Y
      exact act.toContinuousBilinearMap_apply X Y
    simpa only [L', L, torusDivergenceHeatOperator, D, c, covLapDivergencePotential,
      sub_add_cancel, Finset.sum_add_distrib, add_assoc, ha] using
      (covLap_eq_sum_torusPartial_add a (hSlice.of_le (by simp)) hf x).symm
  have hEquiv (v : ℝ → Torus2 → E) :
      IsPropagationFrom L' κ U v₀ v ↔ IsPropagationFrom L κ U v₀ v := by
    constructor
    · intro hv
      refine ⟨⟨hv.1.1, fun t ht x => ?_⟩, hv.2⟩
      have hSlice := contDiff_torusLift_slice (f := v) hv.1.1 (interior_subset ht)
      rw [← hEq t (interior_subset ht) (v t) (hSlice.of_le (by simp)) x]
      exact hv.1.2 t ht x
    · intro hv
      refine ⟨⟨hv.1.1, fun t ht x => ?_⟩, hv.2⟩
      have hSlice := contDiff_torusLift_slice (f := v) hv.1.1 (interior_subset ht)
      rw [hEq t (interior_subset ht) (v t) (hSlice.of_le (by simp)) x]
      exact hv.1.2 t ht x
  have hExp : κ + κ / 2 < 1 := by linarith
  obtain ⟨v, hv⟩ := exists_isPropagationFrom_torusDivergenceHeatOperator
    hκ hκ' hU.1 hκ.le hExp hC hv₀ D c (fun j => (hD j).mono hSub) (hc.mono hSub) hND hNc
  refine ⟨⟨v, (hEquiv v).1 hv⟩, fun v w hv hw => ?_⟩
  exact eqOn_isPropagationFrom_torusDivergenceHeatOperator
    hκ hκ' hU.1 hκ.le hExp hC D c (fun j => (hD j).mono hSub) (hc.mono hSub) hND hNc
    ((hEquiv v).2 hv) ((hEquiv w).2 hw)

private theorem restartHorizon_scalar_norm_le
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v))
    (hSkew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {C₀ κ δ T U : ℝ}, 0 ≤ C₀ → 0 < κ → κ < 1 / 2 → δ ≤ κ / 2 →
      0 < T → T ≤ 1 → U ∈ Ioc (0 : ℝ) 1 →
      ∀ {A : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ici 0) A →
      gronwallFactor C₀ (fun s => curvature S (A s)) 0 U *
        (1 + curvNorm S A (fun s => curvature S (A s)) 0 U 1) ≤ ENNReal.ofReal (U ^ (-δ)) →
      ∀ v₀ : TestDual E, covHolderNorm act κ (-κ) U A v₀ ≤
        ENNReal.ofReal (K * T ^ (-κ / 2)) * covHolderNorm act κ (-κ) T A v₀ := by
  have hGaussian j :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian
      S act j
  choose C hC hRow using hGaussian
  let D := 2 * (C 0 + C 1)
  let Q := 32 * Real.pi
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (add_nonneg (hC 0).le (hC 1).le)
  have hCD {j : ℕ} (hj : j ≤ 1) : 2 * C j ≤ D := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact le_add_of_nonneg_right (hC 1).le
    · exact le_add_of_nonneg_left (hC 0).le
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  refine ⟨max 1 (8 * (D * Q)), le_max_left _ _, ?_⟩
  intro C₀ κ δ T U hC₀ hκ hκ' hδ hT hT₁ hU A hA hP v₀
  by_cases hUT : U ≤ T
  · exact restartHorizon_le_mul (covHolderNorm_le_of_horizon_le act hUT A v₀)
      (restartHorizon_weight_ge_one hκ.le hT hT₁ (le_max_left _ _))
  have hTU := le_of_lt (lt_of_not_ge hUT)
  have hClosed (b : ℝ) : IsYMFlowOn S (Icc 0 b) A := hA.mono fun _ h => h.1
  have hOpen : IsYMFlowOn S (Ioc 0 U) A := (hClosed U).mono Ioc_subset_Icc_self
  let F (s : ℝ) := curvature S (A s)
  let P := gronwallFactor C₀ F 0 U * (1 + curvNorm S A F 0 U 1)
  let L (s : ℝ) := covLap act (A s)
  let G (s : ℝ) (i : Fin 2) := covD act (A s) i
  change (⨅ v, ⨅ _ : IsPropagationFrom L κ U v₀ v, covHolderNormOf G (-κ) U v) ≤ _
  refine restartHorizon_iInf_le G hκ.le hT hT₁ (le_max_left _ _) ?_ ?_ hTU ?_
  · exact fun hd => (restartHorizon_scalar_propagation S act hκ hκ' hU (hClosed U) hd).1
  · intro v w hv hw
    obtain ⟨trace, hTrace, hTrace₀, -⟩ := hv.2.1
    have hd : v₀ ∈ negHolderSpace (-κ) := hTrace₀ ▸ hTrace.1 0 ⟨le_rfl, hT.le⟩
    exact (restartHorizon_scalar_propagation S act hκ hκ' ⟨hT, hT₁⟩ (hClosed T) hd).2
      v w hv hw
  intro v hv
  obtain ⟨q, hq⟩ :=
    (exists_isCovHeatKernel_and_unique_on_of_smooth_skewAction act hSkew hOpen.1).1
  let r := T / 2
  have hWord (t : ℝ) (ht : t ∈ Ioc T U) (w : List (Fin 2)) (hw : w.length ≤ 1) (x : Torus2) :
      ENNReal.ofReal ((t - r) ^ ((w.length : ℝ) / 2)) *
        ‖covariantDerivativeWord act (A t) (v t) w x‖ₑ ≤
        ENNReal.ofReal (D * Q) * P * (⨆ y : Torus2, ‖v r y‖ₑ) := by
    have hr : 0 < r := half_pos hT
    have hrt : r < t := (half_lt_self hT).trans ht.1
    have hd := sub_pos.mpr hrt
    have hLag : t - r ≤ 1 := (sub_le_self _ hr.le).trans (ht.2.trans hU.2)
    have hSub : Icc r U ⊆ Ioc 0 U := fun _ h => ⟨hr.trans_le h.1, h.2⟩
    have hv' : IsClassicalSolOn L (Icc r U) v :=
      ⟨hv.1.1.mono (prod_mono_left hSub), fun s hs => hv.1.2 s (interior_mono hSub hs)⟩
    have hRep (x : Torus2) : (∫ y, q r y t x (v r y)) = v t x :=
      integral_covHeatKernel_apply_classical_eq act hSkew hq le_rfl hr hrt ht.2
        (hOpen.1.mono (prod_mono_left hSub)) hv' x
    rw [restartHorizon_word_eq_integral act hOpen.1 hv hq hr hrt ht.2 hRep w x]
    have hConstant : 32 * Real.pi / (16 * (1 / 16)) = Q := by dsimp only [Q]; ring
    rw [← hConstant]
    refine restartHorizon_integralWord_le hd (by norm_num : 0 < (1 / 16 : ℝ))
      hD w.length x _ _ P fun y => ?_
    let j := w.length
    have hOrder : (1 + curvNorm S A F r t (j - 1) ^ j) ≤ 2 * (1 + curvNorm S A F 0 U 1) := by
      have h : j = 0 ∨ j = 1 := by dsimp only [j]; omega
      have hM := (curvNorm_mono_interval S A F hr.le ht.2 0).trans
        (curvNorm_mono_k S A F 0 U (Nat.zero_le 1))
      have hOne : 1 ≤ (1 + curvNorm S A F 0 U 1) := le_self_add
      rw [two_mul]
      rcases h with h | h
      · simp only [h, pow_zero]
        exact add_le_add hOne hOne
      · simp only [h, Nat.sub_self, pow_one]
        exact (add_le_add_right hM 1).trans le_self_add
    have hExp : Real.exp (-(dist x y) ^ 2 / (16 * (t - r))) /
        Real.sqrt (t - r) ^ (j + 2) =
        (t - r) ^ (-((j : ℝ) + 2) / 2) *
          Real.exp (-((1 / 16) * dist x y ^ 2 / (t - r))) := by
      have hPower : -((j : ℝ) + 2) / 2 = -(1 / 2 * ((j + 2 : ℕ) : ℝ)) := by
        push_cast
        ring
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd.le, hPower, Real.rpow_neg hd.le,
        div_eq_mul_inv, mul_comm]
      congr 2
      field_simp [hd.ne']
    have h := hRow j hLie hSkew hOpen hq hr hrt ht.2 hLag y x w rfl
    rw [hExp, ofReal_norm] at h
    refine h.trans (mul_le_mul' ?_ le_rfl)
    have hControl : 1 + curvNorm S A F 0 U 1 ≤ P := by
      simpa only [one_mul] using mul_le_mul'
        (one_le_gronwallFactor hC₀ F 0 U) (le_refl (1 + curvNorm S A F 0 U 1))
    calc
      _ ≤ ENNReal.ofReal (C j) * (2 * P) :=
        mul_le_mul' le_rfl (hOrder.trans (mul_le_mul' le_rfl hControl))
      _ = ENNReal.ofReal (2 * C j) * P := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        ac_rfl
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (hCD hw)) le_rfl
  refine restartHorizon_normOf_le G v hκ.le (by linarith) hδ hT hTU hU.2
    (mul_nonneg hD hQ) hP ?_ ?_
  · intro t ht x
    simpa only [List.length_nil, Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, covariantDerivativeWord] using hWord t ht [] (by simp) x
  · intro t ht i x
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one,
      ← Real.sqrt_eq_rpow, covariantDerivativeWord] using hWord t ht [i] (by simp) x

private theorem restartHorizon_parameter_range :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 ∧
      deltaLossOf ϰ ≤ kappaOf ϰ / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hκ₀ : 0 < kappaOf ϰ := pow_pos hϰ.1 _
  have hκ₁ : kappaOf ϰ < 1 / 2 := by
    refine lt_of_le_of_lt ?_ hϰ.2
    simpa only [kappaOf, pow_one] using pow_le_pow_of_le_one hϰ.1.le
      (hϰ.2.le.trans (by norm_num)) (by decide : 1 ≤ (64 : ℕ))
  have hδ : deltaLossOf ϰ = kappaOf ϰ ^ 4 := by
    rw [kappaOf, deltaLossOf, ← pow_mul]
  have hCube : kappaOf ϰ ^ 3 ≤ kappaOf ϰ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hκ₀.le
      (hκ₁.le.trans (by norm_num)) (by decide : 1 ≤ (3 : ℕ))
  refine ⟨hκ₀, hκ₁, ?_⟩
  rw [hδ, pow_succ]
  exact (mul_le_mul_of_nonneg_right (hCube.trans hκ₁.le) hκ₀.le).trans_eq (by ring)

/-- Internal, TeX L7200–7228. All three heat norms extend along the same smooth flow with
factor `K * T ^ (-κ / 2)`, leaving the short comparison's loss for the S6 assembly. -/
theorem eventually_restartHorizon_covHolderNorms_le_without_additional_loss
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let δ := deltaLossOf ϰ
      ∃ K : ℝ, 1 ≤ K ∧
        ∀ {T U : ℝ}, 0 < T → T ≤ 1 → U ∈ Ioc (0 : ℝ) 1 →
        ∀ {a : Torus2 → OneFormVal 𝔤} {A : ℝ → Torus2 → OneFormVal 𝔤},
          IsSmoothYMFlowFrom S a A →
          gronwallFactor C₀ (fun s => curvature S (A s)) 0 U *
            (1 + curvNorm S A (fun s => curvature S (A s)) 0 U 1) ≤
              ENNReal.ofReal (U ^ (-δ)) →
          ∀ (u₀ : TestDual (OneFormVal 𝔤)) (v₀ : TestDual V),
            covHolderNormCurv S S.bracket κ (-κ) U A u₀ ≤
              ENNReal.ofReal (K * T ^ (-κ / 2)) *
                covHolderNormCurv S S.bracket κ (-κ) T A u₀ ∧
            covHolderNorm (oneFormAct S.bracket) κ (-κ) U A u₀ ≤
              ENNReal.ofReal (K * T ^ (-κ / 2)) *
                covHolderNorm (oneFormAct S.bracket) κ (-κ) T A u₀ ∧
            covHolderNorm (higgsAct S) κ (-κ) U A v₀ ≤
              ENNReal.ofReal (K * T ^ (-κ / 2)) *
                covHolderNorm (higgsAct S) κ (-κ) T A v₀ := by
  obtain ⟨Kₙ, _, hN⟩ := restartHorizon_scalar_norm_le S (oneFormAct S.bracket)
    (oneFormAct_bracket S S.bracket S.bracket_act) (oneFormAct_skew S.bracket S.inner_bracket_left)
  obtain ⟨Kᵥ, _, hV⟩ := restartHorizon_scalar_norm_le S (higgsAct S)
    S.ρStar_act S.inner_rhoStar_left
  filter_upwards [restartHorizon_curved_norm_le S, eventually_ge_atTop (0 : ℝ)] with C₀ hF hC₀
  obtain ⟨Kf, hKf, hF⟩ := hF
  filter_upwards [restartHorizon_parameter_range] with ϰ ⟨hκ, hκ', hδ⟩
  refine ⟨max Kf (max Kₙ Kᵥ), hKf.trans (le_max_left _ _), ?_⟩
  intro T U hT hT₁ hU a A hA hP u₀ v₀
  have hMono {K K' : ℝ} (h : K ≤ K') :
      ENNReal.ofReal (K * T ^ (-kappaOf ϰ / 2)) ≤
        ENNReal.ofReal (K' * T ^ (-kappaOf ϰ / 2)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hT.le _))
  exact ⟨(hF hκ hκ' hδ hT hT₁ hU hA.1 hP u₀).trans
      (mul_le_mul' (hMono (le_max_left _ _)) le_rfl),
    (hN hC₀ hκ hκ' hδ hT hT₁ hU hA.1 hP u₀).trans
      (mul_le_mul' (hMono ((le_max_left _ _).trans (le_max_right _ _))) le_rfl),
    (hV hC₀ hκ hκ' hδ hT hT₁ hU hA.1 hP v₀).trans
      (mul_le_mul' (hMono ((le_max_right _ _).trans (le_max_right _ _))) le_rfl)⟩

/-- Internal, TeX L7200–7228. The same-flow estimate has factor `K * T ^ (-κ / 2 - δ)`.
The S6 assembly must compose `eventually_restartHorizon_covHolderNorms_le_without_additional_loss`
with the short clause. Using this theorem in that composition would give `T ^ (-κ / 2 - 2 * δ)`. -/
theorem eventually_restartHorizon_covHolderNorms_le (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let δ := deltaLossOf ϰ
      ∃ K : ℝ, 1 ≤ K ∧
        ∀ {T U : ℝ}, 0 < T → T ≤ 1 → U ∈ Ioc (0 : ℝ) 1 →
        ∀ {a : Torus2 → OneFormVal 𝔤} {A : ℝ → Torus2 → OneFormVal 𝔤},
          IsSmoothYMFlowFrom S a A →
          gronwallFactor C₀ (fun s => curvature S (A s)) 0 U *
            (1 + curvNorm S A (fun s => curvature S (A s)) 0 U 1) ≤
              ENNReal.ofReal (U ^ (-δ)) →
          ∀ (u₀ : TestDual (OneFormVal 𝔤)) (v₀ : TestDual V),
            covHolderNormCurv S S.bracket κ (-κ) U A u₀ ≤
              ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) *
                covHolderNormCurv S S.bracket κ (-κ) T A u₀ ∧
            covHolderNorm (oneFormAct S.bracket) κ (-κ) U A u₀ ≤
              ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) *
                covHolderNorm (oneFormAct S.bracket) κ (-κ) T A u₀ ∧
            covHolderNorm (higgsAct S) κ (-κ) U A v₀ ≤
              ENNReal.ofReal (K * T ^ (-κ / 2 - δ)) *
                covHolderNorm (higgsAct S) κ (-κ) T A v₀ := by
  filter_upwards [eventually_restartHorizon_covHolderNorms_le_without_additional_loss S] with C₀ h
  filter_upwards [h] with ϰ hϰ
  obtain ⟨K, hK, hBounds⟩ := hϰ
  refine ⟨K, hK, ?_⟩
  intro T U hT hT₁ hU a A hA hP u₀ v₀
  have hδ : 0 ≤ deltaLossOf ϰ := (by decide : Even (256 : ℕ)).pow_nonneg ϰ
  have hMono : ENNReal.ofReal (K * T ^ (-kappaOf ϰ / 2)) ≤
      ENNReal.ofReal (K * T ^ (-kappaOf ϰ / 2 - deltaLossOf ϰ)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hT hT₁ (sub_le_self _ hδ)) (zero_le_one.trans hK))
  obtain ⟨hF, hN, hV⟩ := hBounds hT hT₁ hU hA hP u₀ v₀
  exact ⟨hF.trans (mul_le_mul' hMono le_rfl), hN.trans (mul_le_mul' hMono le_rfl),
    hV.trans (mul_le_mul' hMono le_rfl)⟩

end YangMillsGlobal.Proofs

end
