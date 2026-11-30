/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.RestartEstimates

import Mathlib.Analysis.InnerProductSpace.Calculus
import YangMillsGlobal.Deterministic.ConnectionCorrectionJets
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemInitialTrace
import YangMillsGlobal.Deterministic.SystemNormTransfer
import YangMillsGlobal.Gauge.FourierDensity
import YangMillsGlobal.Heat.CovariantRoughPropagation
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.KernelUniqueness
import YangMillsGlobal.Heat.RoughStartScalarDomination
import YangMillsGlobal.Heat.RoughStartScalarLp
import YangMillsGlobal.Heat.RoughStartScalarRestart
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.LocalTheory.LinearEvolution
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantComparison

/-! # Deterministic Higgs estimates on a weighted background

In §5 of `Yang-Mills_Global.tex` (L6704–6712, L6828–6835), the background
curvature weights and Higgs continuity weights use the same exponent. These
estimates allow the background weight to be larger, as needed for Assumption B
(L9184–9190) and the doubled curvature weights in the footnote at L10669.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem linearHiggsNorm_le_four_mul_of_word_bounds (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T κ : ℝ) (v : ℝ → Torus2 → V) (M : ℝ≥0∞)
    (h : ∀ (j : Fin 3) (w : List (Fin 2)), w.length = j →
      ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
        ENNReal.ofReal (t ^ (((j : ℕ) + κ) / 2) * ‖covariantDerivativeWord
          ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x‖) ≤ M) :
    deterministicLinearHiggsNorm S B T κ v ≤ 4 * M := by
  unfold deterministicLinearHiggsNorm
  refine iSup_le fun j => (List.sum_le_sum (g := fun _ => M) fun w hw => ?_).trans ?_
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm] using
      h j w (mem_covariantDerivativeWords_iff.mp hw) t ht x
  · have hLength : (covariantDerivativeWords (j : ℕ)).length ≤ 4 := by
      fin_cases j <;> decide
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hLength) le_rfl

private theorem exists_weighted_scalar_midpoint_word_le (S : YMHSetting n 𝔤 V) (k : ℕ)
    (hk : k ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → ∀ {v₀ : TestDual V} {v : ℝ → Torus2 → V},
      IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
      ∀ t ∈ Ioc 0 T, t ≤ 2 → ∀ w : List (Fin 2), w.length = k → ∀ x : Torus2,
        ENNReal.ofReal (t ^ (((k : ℝ) + κ) / 2) * ‖covariantDerivativeWord
          ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B t) (v t) w x‖) ≤
          ENNReal.ofReal C * (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1 ^ k) *
            ENNReal.ofReal (t ^ (κ / 2) * ⨆ y : Torus2, ‖v (t / 2) y‖) := by
  obtain ⟨C, hC, hE⟩ := exists_norm_covariantDerivativeWord_isCovHeatPropagation_le_half
    (n := n) (𝔤 := 𝔤) (V := V) k
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let c := 4 * ‖act.toContinuousBilinearMap‖
  let D := max 1 (c ^ k)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 < D := one_pos.trans_le (le_max_left _ _)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro κ T B hB v₀ v hv t ht ht₂ w hw x
  let N := scalarTerminalWordCurvatureControl S act B (t / 2) t k
  let F := curvNorm S B (fun r => curvature S (B r)) 0 T 1
  have hs := half_pos ht.1
  have hst := half_lt_self ht.1
  have hN : 0 ≤ N := (Proofs.exists_terminal_window_scalarWordCurvatureRate_le
    S act hB hs hst ht.2 k).1
  have hControl := ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
    S act hB hs hst ht.2 k
  have hGain : 1 + ENNReal.ofReal N ^ k ≤ ENNReal.ofReal D * (1 + F ^ k) := by
    have hQ := (curvNorm_mono_interval S B (fun r => curvature S (B r)) hs.le ht.2
      (k - 1)).trans (curvNorm_mono_k S B _ 0 T (show k - 1 ≤ 1 by omega))
    have hPow := pow_le_pow_left' (hControl.trans (mul_le_mul' le_rfl hQ)) k
    rw [mul_pow, ← ENNReal.ofReal_pow hc] at hPow
    rw [mul_add, mul_one, ← ENNReal.ofReal_one]
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (hPow.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))
  have hPow : t ^ (((k : ℝ) + κ) / 2) = t ^ (κ / 2) * Real.sqrt t ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.1.le, ← Real.rpow_add ht.1]
    congr 1
    ring
  have hReal := mul_le_mul_of_nonneg_left (hE S hB hv t ht ht₂ w hw x)
    (Real.rpow_nonneg ht.1.le (κ / 2))
  change t ^ (κ / 2) * (Real.sqrt t ^ k * _) ≤
    t ^ (κ / 2) * (C * (1 + N ^ k) * _) at hReal
  rw [← mul_assoc, ← hPow] at hReal
  rw [show t ^ (κ / 2) * (C * (1 + N ^ k) * (⨆ y : Torus2, ‖v (t / 2) y‖)) =
    C * ((1 + N ^ k) * (t ^ (κ / 2) * ⨆ y : Torus2, ‖v (t / 2) y‖)) by ring] at hReal
  have h := ENNReal.ofReal_le_ofReal hReal
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (add_nonneg zero_le_one (pow_nonneg hN _)),
    ENNReal.ofReal_add zero_le_one (pow_nonneg hN _), ENNReal.ofReal_one,
    ENNReal.ofReal_pow hN] at h
  refine h.trans ?_
  simp only [ENNReal.ofReal_mul hC.le, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  rw [← mul_assoc (ENNReal.ofReal D)]
  exact mul_le_mul' hGain le_rfl

/-- Internal (L6837–6841). Identify the class-κ norm with the given propagation
using uniqueness in the wider class σ, then bound order two by restarting at `t / 2`. -/
theorem exists_deterministicLinearHiggsNorm_rough_le_of_weight (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ σ T : ℝ}, 0 < κ → κ ≤ σ → σ < 1 / 2 → 0 < T → T ≤ 1 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
        (∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
          t ^ ((2 + σ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D) →
        ∀ {v₀ : TestDual V} {v : ℝ → Torus2 → V},
          IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
          deterministicLinearHiggsNorm S B T κ v ≤
            ENNReal.ofReal C * (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1 ^ 2) *
              covHolderNorm ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (-κ) T B v₀ := by
  obtain ⟨C, hC, hRestart⟩ := exists_weighted_scalar_midpoint_word_le S 2 le_rfl
  let d := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨4 * (1 + C * d), by positivity, ?_⟩
  intro κ σ T hκ hκσ hσ hT hT₁ B hB hDF v₀ v hv
  let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
  let H := covHolderNormOf (fun s i => covD act (B s) i) (-κ) T v
  let F := curvNorm S B (fun r => curvature S (B r)) 0 T 1
  have hvσ := isCovHeatPropagation_mono_class hκ hκσ hv
  have hv₀ : v₀ ∈ negHolderSpace (-σ) := by
    obtain ⟨w, hw, hw₀, -⟩ := hvσ.2.1
    rw [← hw₀]
    exact hw.1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨-, -, huniq⟩ := exists_isCovHeatPropagation_with_estimate_of_roughEvolution
    S (hκ.trans_le hκσ) hσ hT hB hDF hv₀
  have hNorm : covHolderNorm act κ (-κ) T B v₀ = H := by
    unfold covHolderNorm
    refine le_antisymm (iInf_le_of_le v (iInf_le_of_le hv le_rfl)) ?_
    refine le_iInf fun u => le_iInf fun hu => ?_
    exact (covHolderNormOf_congr_Ioc _ _ _
      (huniq v u hvσ (isCovHeatPropagation_mono_class hκ hκσ hu))).le
  have h₀ (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ENNReal.ofReal (t ^ (κ / 2)) * (⨆ x : Torus2, ‖v t x‖ₑ) ≤ H := by
    have hCap := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by positivity : 0 ≤ κ / 2)
    have h : ENNReal.ofReal (min (t ^ (-(-κ) / 2)) 1) * (⨆ x : Torus2, ‖v t x‖ₑ) ≤ H := by
      refine le_trans ?_ (le_max_left _ _)
      exact le_iSup_of_le t (by rw [iSup_pos ht])
    simpa only [neg_neg, min_eq_left hCap] using h
  have h₁ (t : ℝ) (ht : t ∈ Ioc 0 T) (i : Fin 2) (x : Torus2) :
      ENNReal.ofReal (t ^ ((1 + κ) / 2) * ‖covD act (B t) i (v t) x‖) ≤ H := by
    have hCap := Real.rpow_le_one ht.1.le (ht.2.trans hT₁) (by positivity : 0 ≤ (1 + κ) / 2)
    have h : ENNReal.ofReal (min (t ^ ((-(-κ) + 1) / 2)) 1) *
        (∑ j : Fin 2, ⨆ y : Torus2, ‖covD act (B t) j (v t) y‖ₑ) ≤ H := by
      refine le_trans ?_ (le_max_right _ _)
      exact le_iSup_of_le t (by rw [iSup_pos ht])
    rw [neg_neg, add_comm κ 1, min_eq_left hCap] at h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    refine le_trans (mul_le_mul' le_rfl ?_) h
    exact (le_iSup (fun y => ‖covD act (B t) i (v t) y‖ₑ) x).trans
      (Finset.single_le_sum (f := fun j => ⨆ y : Torus2, ‖covD act (B t) j (v t) y‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ i))
  have hData (t : ℝ) (ht : t ∈ Ioc 0 T) :
      ENNReal.ofReal (t ^ (κ / 2) * (⨆ y : Torus2, ‖v (t / 2) y‖)) ≤ ENNReal.ofReal d * H := by
    have hs := half_pos ht.1
    have hSplit : t ^ (κ / 2) = (2 : ℝ) ^ (κ / 2) * (t / 2) ^ (κ / 2) := by
      rw [← Real.mul_rpow (by norm_num) hs.le, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hSplit, mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : κ / 2 ≤ 1 / 4)
    · refine (mul_le_mul' le_rfl (ofReal_iSup_le_iSup_ofReal _)).trans ?_
      simpa only [ofReal_norm] using h₀ (t / 2) ⟨hs, (half_lt_self ht.1).le.trans ht.2⟩
  let M := ENNReal.ofReal (1 + C * d) * (1 + F ^ 2) * H
  have hCoeff : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + C * d) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hC.le hd.le))
  have hHM : H ≤ M := by
    simpa only [one_mul] using
      (mul_le_mul' (mul_le_mul' hCoeff (le_self_add : (1 : ℝ≥0∞) ≤ 1 + F ^ 2)) le_rfl :
        (1 : ℝ≥0∞) * 1 * H ≤ M)
  have hFinal : 4 * M = ENNReal.ofReal (4 * (1 + C * d)) * (1 + F ^ 2) * H := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp only [M, mul_assoc]
  rw [hNorm, ← hFinal]
  refine linearHiggsNorm_le_four_mul_of_word_bounds S B T κ v M ?_
  intro j w hw t ht x
  fin_cases j
  · have hw₀ : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    simpa only [Fin.val_zero, Nat.cast_zero, zero_add, covariantDerivativeWord,
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm] using
      (mul_le_mul' le_rfl (le_iSup (fun y => ‖v t y‖ₑ) x)).trans ((h₀ t ht).trans hHM)
  · obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hw
    simpa only [Fin.val_mk, Nat.cast_one, covariantDerivativeWord] using (h₁ t ht i x).trans hHM
  · refine (hRestart hB hv t ht (by linarith [ht.2]) w hw x).trans ?_
    refine (mul_le_mul' le_rfl (hData t ht)).trans ?_
    rw [show ENNReal.ofReal C * (1 + F ^ 2) * (ENNReal.ofReal d * H) =
        ENNReal.ofReal (C * d) * (1 + F ^ 2) * H by rw [ENNReal.ofReal_mul hC.le]; ac_rfl]
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))
      le_rfl) le_rfl

/-- Internal (L6894–6901). Use flat heat domination in the wider class σ at the
midpoint and restart to bound the class-κ norm through order two. -/
theorem exists_deterministicLinearHiggsNorm_regular_le_of_weight (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ σ T r : ℝ}, 0 < κ → κ ≤ σ → σ < 1 / 2 → 0 < T → T ≤ 1 →
      1 ≤ r → 1 / r ≤ κ / 2 →
      ∀ {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
        (∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
          t ^ ((2 + σ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D) →
        ∀ {f : Torus2 → V}, MemLp f (ENNReal.ofReal r) →
          ∀ {v₀ : TestDual V}, IsRepresentedBy v₀ f →
            ∀ {v : ℝ → Torus2 → V},
              IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
              deterministicLinearHiggsNorm S B T κ v ≤
                ENNReal.ofReal (C * T ^ (κ / 2 - 1 / r)) *
                  (1 + curvNorm S B (fun t => curvature S (B t)) 0 T 1) ^ 2 *
                  eLpNorm f (ENNReal.ofReal r) volume := by
  obtain ⟨A, hA, hFlat⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  have hA₀ := zero_lt_one.trans_le hA
  choose C hC hRestart using fun j : Fin 3 =>
    exists_weighted_scalar_midpoint_word_le S j (by omega)
  let D := ∑ j : Fin 3, C j
  have hCD (j : Fin 3) : C j ≤ D := Finset.single_le_sum
    (fun i _ => (hC i).le) (Finset.mem_univ j)
  have hD : 0 < D := (hC 0).trans_le (hCD 0)
  refine ⟨16 * D * A, by positivity, ?_⟩
  intro κ σ T r hκ hκσ hσ hT hT₁ hr hκr B hB hDF f hf v₀ hrep v hv
  let I : ℝ := (∫ y, ‖f y‖ ^ r) ^ (1 / r)
  let F := curvNorm S B (fun r => curvature S (B r)) 0 T 1
  have hI : 0 ≤ I := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hp : 1 ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hr₀ := zero_lt_one.trans_le hr
  have hLp : eLpNorm f (ENNReal.ofReal r) volume = ENNReal.ofReal I := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr hr₀)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr₀.le, ← one_div]
  let P := T ^ (κ / 2 - 1 / r)
  have hP : 0 ≤ P := Real.rpow_nonneg hT.le _
  let M := ENNReal.ofReal (4 * D * A * P) * (1 + F) ^ 2 * ENNReal.ofReal I
  have hFinal : 4 * M = ENNReal.ofReal (16 * D * A * P) * (1 + F) ^ 2 * ENNReal.ofReal I := by
    have h : 16 * D * A * P = 4 * (4 * D * A * P) := by ring
    rw [h, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    simp only [M, mul_assoc]
  rw [hLp, ← hFinal]
  refine linearHiggsNorm_le_four_mul_of_word_bounds S B T κ v M ?_
  intro j w hw t ht x
  have hs : t / 2 ∈ Ioc 0 T := ⟨half_pos ht.1, (half_lt_self ht.1).le.trans ht.2⟩
  have hSup : (⨆ y : Torus2, ‖v (t / 2) y‖) ≤ A * (t / 2) ^ (-(1 / r)) * I := by
    refine ciSup_le fun y => ?_
    exact (norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable
      S (hκ.trans_le hκσ) hσ hT hB hDF (hf.integrable hp) hrep
        (isCovHeatPropagation_mono_class hκ hκσ hv) hs y).trans
      (hFlat hr hs.1 (hs.2.trans hT₁) hf y)
  have hTwo : (2 : ℝ) ^ (1 / r) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      ((div_le_one hr₀).2 hr)
  have hTime : t ^ (κ / 2) * (t / 2) ^ (-(1 / r)) ≤ 2 * P := by
    rw [Real.div_rpow ht.1.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, ← mul_assoc, ← Real.rpow_add ht.1, ← sub_eq_add_neg]
    exact mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 (sub_nonneg.mpr hκr))
      hTwo (Real.rpow_nonneg (by norm_num) _) hP |>.trans_eq (mul_comm P 2)
  have hData : t ^ (κ / 2) * (⨆ y : Torus2, ‖v (t / 2) y‖) ≤ 2 * A * P * I := calc
    _ ≤ t ^ (κ / 2) * (A * (t / 2) ^ (-(1 / r)) * I) :=
      mul_le_mul_of_nonneg_left hSup (Real.rpow_nonneg ht.1.le _)
    _ = A * (t ^ (κ / 2) * (t / 2) ^ (-(1 / r))) * I := by ring
    _ ≤ A * (2 * P) * I := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hTime hA₀.le) hI
    _ = _ := by ring
  have hGain : 1 + F ^ (j : ℕ) ≤ 2 * (1 + F) ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ le_self_add) ((pow_le_pow_left' le_add_self _).trans
      (pow_le_pow_right' le_self_add (show (j : ℕ) ≤ 2 by omega)))
  refine (hRestart j hB hv t ht (by linarith [ht.2]) w hw x).trans ?_
  refine (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hCD j)) hGain)
    (ENNReal.ofReal_le_ofReal hData)).trans_eq ?_
  have h : 4 * D * A * P = D * 2 * (2 * A * P) := by ring
  dsimp only [M]
  rw [h, ENNReal.ofReal_mul (show 0 ≤ D * 2 by positivity), ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_mul (show 0 ≤ 2 * A * P by positivity)]
  simp only [mul_assoc]
  rw [mul_left_comm ((1 + F) ^ 2) (ENNReal.ofReal (2 * (A * P)))]

private theorem forceJet_le_of_finite_continuityNorm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) {T a : ℝ} (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hNorm : deterministicContinuityNorm act B T a u ≠ ⊤)
    {j : ℕ} (hj : j ≤ 2) {t : ℝ} (ht : t ∈ Ioc 0 T) (x : Torus2) :
    deterministicForceJetSize act (B t) (u t) x j ≤
      (deterministicContinuityNorm act B T a u).toReal * t ^ (-((j : ℝ) + a) / 2) := by
  let k : Fin 3 := ⟨j, by omega⟩
  let jet (i : Fin 3) (s : ℝ) (y : Torus2) := ENNReal.ofReal
    (s ^ ((((i : ℕ) : ℝ) + a) / 2) * deterministicForceJetSize act (B s) (u s) y i)
  have hCmp := (deterministicContinuityNorm_compare_pointwise_jets (a := a) act hT hB hu).1
  have hPoint : jet k t x ≤ deterministicContinuityNorm act B T a u :=
    (le_iSup_of_le k (le_iSup_of_le t (le_iSup_of_le ht (le_iSup (jet k t) x)))).trans hCmp
  have hReal := (ENNReal.ofReal_le_iff_le_toReal hNorm).mp hPoint
  change t ^ (((j : ℝ) + a) / 2) * deterministicForceJetSize act (B t) (u t) x j ≤ _ at hReal
  rw [neg_div, Real.rpow_neg ht.1.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mpr (by rwa [mul_comm])

private theorem le_mul_rpow_neg_of_weighted_le {t a y c : ℝ} (ht : 0 < t) (h : t ^ a * y ≤ c) :
    y ≤ c * t ^ (-a) := by
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht _)).mpr (by rwa [mul_comm])

private theorem contDiffOn_higgsForce_lift (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => B z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => C z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => H z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) =>
      deterministicHiggsForce S (B z.1) (C z.1) (H z.1) (torusProj z.2))
      (Ioc 0 T ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  let a := z.1 / 2
  have ha : a < z.1 := half_lt_self hz.1.1
  have hsub : Icc a T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
    prod_mono (fun _ ht => ⟨(half_pos hz.1.1).trans_le ht.1, ht.2⟩) Subset.rfl
  refine ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨ha, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono (s := Icc a T ×ˢ univ) ?_
    (fun _ ht => ⟨⟨ht.2.1.le, ht.1.1.2⟩, ht.1.2⟩)
  have hρ (j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (Fin 2 → ℝ) => S.ρStar (C p.1 (torusProj p.2) j)) (Icc a T ×ˢ univ) := by
    let ρj := S.ρStar.toContinuousLinearMap.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j)
    exact ρj.contDiff.comp_contDiffOn (hC.mono hsub)
  have hD (j : Fin 2) := contDiffOn_covD_torusLift (higgsAct S) (ha.trans_le hz.1.2)
    (m := (⊤ : ℕ∞)) (hB.mono hsub) (hH.mono hsub) j
  have hCube : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) =>
      ‖H p.1 (torusProj p.2)‖ ^ 2 • H p.1 (torusProj p.2)) (Icc a T ×ˢ univ) := by
    simpa only [real_inner_self_eq_norm_sq] using
      ((hH.mono hsub).inner ℝ (hH.mono hsub)).fun_smul (hH.mono hsub)
  unfold deterministicHiggsForce
  exact
    ((ContDiffOn.sum (s := Finset.univ)
      (fun j _ => ((hρ j).clm_apply (hD j)).const_smul (2 : ℝ))).add
      (ContDiffOn.sum (s := Finset.univ)
        (fun j _ => (hρ j).clm_apply ((hρ j).clm_apply (hH.mono hsub))))).sub hCube

private theorem higgsPropagation_hasWeakInitialTrace (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hκ : 0 < κ) (hκ₂ : κ ≤ 2) (hT : 0 < T)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {v₀ : TestDual V} {v : ℝ → Torus2 → V}
    (hv : IsCovHeatPropagation (higgsAct S) κ T B v₀ v) : HasWeakInitialTrace T v v₀ := by
  obtain ⟨w, hw, hw₀, hrep⟩ := hv.2.1
  intro φ
  have hN := (hw.2 0 ⟨le_rfl, hT.le⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have hFinite : ∀ᶠ s in 𝓝[Ioc 0 T] (0 : ℝ), negHolderNorm (-κ) (w s - w 0) ≠ ⊤ :=
    (hN.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).mono fun _ hs => hs.ne
  have hReal : Tendsto (fun s => (negHolderNorm (-κ) (w s - w 0)).toReal)
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hN
  have hEval : Tendsto (fun s => (w s - w 0) φ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s =>
      negNormOrderConst * (negHolderNorm (-κ) (w s - w 0)).toReal * cNorm 6 φ)
    · exact hFinite.mono fun s hs => norm_apply_le_negHolderNorm_mul_cNorm hκ hκ₂ hs φ
    · simpa only [mul_zero, zero_mul] using (hReal.const_mul negNormOrderConst).mul_const
        (cNorm 6 (φ : Torus2 → ℝ))
  have hLimit := hEval.add (tendsto_const_nhds (x := w 0 φ))
  rw [zero_add] at hLimit
  rw [← hw₀]
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [LinearMap.sub_apply, sub_add_cancel, hrep s hs φ]

omit [FiniteDimensional ℝ V] in
private theorem hasWeakInitialTrace_sub_of_smooth {T : ℝ} {u v : ℝ → Torus2 → V}
    {u₀ v₀ : TestDual V}
    (hu : HasWeakInitialTrace T u u₀) (hv : HasWeakInitialTrace T v v₀)
    (huSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ))
    (hvSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => v z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) : HasWeakInitialTrace T (u - v) (u₀ - v₀) := by
  intro φ
  have hφLift : ContDiff ℝ (⊤ : ℕ∞) ((φ : Torus2 → ℝ) ∘ torusProj) := φ.2
  have hφ := continuous_of_continuous_comp_torusProj hφLift.continuous
  have hInt {f : ℝ → Torus2 → V}
      (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => f z.1 (torusProj z.2))
        (Ioc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioc 0 T) :
      Integrable (fun x => (φ : Torus2 → ℝ) x • f t x) :=
    (hφ.smul (continuous_of_continuous_comp_torusProj
      (contDiff_torusLift_slice hf ht).continuous)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  refine ((hu φ).sub (hv φ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Pi.sub_apply, smul_sub] using
    (integral_sub (hInt huSmooth ht) (hInt hvSmooth ht)).symm

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem hasUniformZeroInitialTrace_of_power_bound {T K γ : ℝ} (hγ : 0 < γ)
    {u : ℝ → Torus2 → V} (h : ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ K * t ^ γ) :
    HasUniformZeroInitialTrace T u := by
  have hPow : Tendsto (fun t : ℝ => t ^ γ) (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hγ.ne'] using
      (Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hLim : Tendsto (fun t : ℝ => ENNReal.ofReal (K * t ^ γ))
      (𝓝[Ioc 0 T] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp (by
        simpa only [mul_zero] using hPow.const_mul K)
  refine tendsto_order.2 ⟨fun a ha => (not_lt_zero ha).elim, fun a ha => ?_⟩
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hLim).2 a ha] with t ht hta
  refine lt_of_le_of_lt (iSup_le fun x => ?_) hta
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (h t ht x)

private theorem exists_weighted_covDiv_le_of_background (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsDeterministicBackground S κ T B₀ B) :
    ∃ D : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ D := by
  let Q (i : Fin 2) := ⨆ t ∈ Ioc 0 T, ⨆ x : Torus2,
    ENNReal.ofReal (t ^ (1 + κ / 2)) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ₑ
  have hQ (i : Fin 2) : Q i ≠ ⊤ :=
    ((Finset.single_le_sum (f := Q) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt
      hB.2.2).ne
  refine ⟨(Q 1).toReal + (Q 0).toReal, fun t ht x => ?_⟩
  have hD (i : Fin 2) : t ^ (1 + κ / 2) *
      ‖covD S.bracket (B t) i (fun y => curvature S (B t) y 0 1) x‖ ≤ (Q i).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal (hQ i)).mp ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ofReal_norm]
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup (fun y =>
      ENNReal.ofReal (t ^ (1 + κ / 2)) *
        ‖covD S.bracket (B t) i (fun z => curvature S (B t) z 0 1) y‖ₑ) x))
  rw [show (2 + κ) / 2 = 1 + κ / 2 by ring]
  refine (mul_le_mul_of_nonneg_left (norm_oneFormVal_le _) (Real.rpow_nonneg ht.1.le _)).trans ?_
  rw [mul_add, covDivCurvature_apply_zero, covDivCurvature_apply_one, norm_neg]
  exact add_le_add (hD 1) (hD 0)

private theorem forcedHiggs_sub_homogeneous (S : YMHSetting n 𝔤 V)
    {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u v G : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hu : IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x) (Ioc 0 T) u)
    (hv : IsClassicalSolOn (fun t => covLap (higgsAct S) (B t)) (Ioc 0 T) v) :
    IsClassicalSolOn (fun t f x => covLap (higgsAct S) (B t) f x + G t x) (Ioc 0 T) (u - v) := by
  refine ⟨hu.1.sub hv.1, fun t ht x => ?_⟩
  have ht' : t ∈ Ioc 0 T := interior_subset ht
  have hLap := covLap_sub_of_contDiff (higgsAct S)
    (contDiff_torusLift_slice (hB.1.of_le (by simp)) ht')
    (contDiff_torusLift_slice (hu.1.of_le (by simp)) ht')
    (contDiff_torusLift_slice (hv.1.of_le (by simp)) ht')
  refine ((hu.2 t ht x).sub (hv.2 t ht x)).congr_deriv ?_
  change covLap (higgsAct S) (B t) (u t) x + G t x - covLap (higgsAct S) (B t) (v t) x =
    covLap (higgsAct S) (B t) (u t - v t) x + G t x
  rw [hLap, Pi.sub_apply]
  abel

omit [FiniteDimensional ℝ 𝔤] in
private theorem deterministicForceJetSize_zero_eq_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (B : Torus2 → OneFormVal 𝔤) (u : Torus2 → E) (x : Torus2) :
    deterministicForceJetSize act B u x 0 = ‖u x‖ := by
  simp [deterministicForceJetSize, covariantDerivativeWords, covariantDerivativeWord]

private theorem exists_higgsForce_power_bound (S : YMHSetting n 𝔤 V)
    {κ T M P : ℝ} (hκ : κ < 1 / 2) (hT₁ : T ≤ 1)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    {B C : ℝ → Torus2 → OneFormVal 𝔤} {H : ℝ → Torus2 → V}
    (hSmooth : ∀ t ∈ Ioc 0 T, ContDiff ℝ 1 (B t ∘ torusProj) ∧
      ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj))
    (hJets : ∀ j : ℕ, j ≤ 2 → ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j ≤ M * t ^ (-(j : ℝ) / 2) ∧
      deterministicForceJetSize (higgsAct S) (B t) (H t) x j ≤ P * t ^ (-((j : ℝ) + κ) / 2)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      ‖deterministicHiggsForce S (B t) (C t) (H t) x‖ ≤ A * t ^ (-((1 + κ) / 2)) := by
  obtain ⟨D, hD, hForce⟩ := exists_deterministicForces_jetSize_le S
  refine ⟨D * (M * P + M ^ 2 * P + P ^ 3), by positivity, fun t ht x => ?_⟩
  have hJ : 0 ≤ deterministicForceJetSize (higgsAct S) (B t) (H t) x 1 := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _
  obtain ⟨hBt, hCt, hHt⟩ := hSmooth t ht
  have h := (hForce hBt hCt hHt x).2.2.1
  simp only [deterministicForceJetSize_zero_eq_norm] at h
  have hC₀ := (hJets 0 (by decide) t ht x).1
  have hH₀ := (hJets 0 (by decide) t ht x).2
  have hH₁ := (hJets 1 (by decide) t ht x).2
  simp only [deterministicForceJetSize_zero_eq_norm, Nat.cast_zero, neg_zero, zero_div,
    Real.rpow_zero, mul_one] at hC₀
  simp only [deterministicForceJetSize_zero_eq_norm, Nat.cast_zero, zero_add, neg_div] at hH₀
  simp only [Nat.cast_one, neg_div] at hH₁
  have hSq : t ^ (-(κ / 2)) ≤ t ^ (-((1 + κ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
  have hCube : (t ^ (-(κ / 2))) ^ 3 ≤ t ^ (-((1 + κ) / 2)) := by
    rw [← Real.rpow_mul_natCast ht.1.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by norm_num; linarith)
  refine h.trans ?_
  calc
    _ ≤ D * (M * (P * t ^ (-((1 + κ) / 2))) + M ^ 2 * (P * t ^ (-(κ / 2))) +
        (P * t ^ (-(κ / 2))) ^ 3) := by gcongr
    _ = D * (M * P * t ^ (-((1 + κ) / 2)) + M ^ 2 * P * t ^ (-(κ / 2)) +
        P ^ 3 * (t ^ (-(κ / 2))) ^ 3) := by ring
    _ ≤ D * (M * P * t ^ (-((1 + κ) / 2)) + M ^ 2 * P * t ^ (-((1 + κ) / 2)) +
        P ^ 3 * t ^ (-((1 + κ) / 2))) := by gcongr
    _ = _ := by ring

private theorem continuityNorm_le_four_mul_linearNorm (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} (hT : 0 < T) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V}
    (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2))
      (Ioc 0 T ×ˢ univ)) :
    deterministicContinuityNorm (higgsAct S) B T κ u ≤
      4 * deterministicLinearHiggsNorm S B T κ u := by
  refine ((deterministicContinuityNorm_compare_pointwise_jets (a := κ)
    (higgsAct S) hT hB.1 hu).2).trans (mul_le_mul' le_rfl ?_)
  refine iSup_le fun j => iSup_le fun t => iSup_le fun ht => iSup_le fun x => ?_
  let p := t ^ ((((j : ℕ) : ℝ) + κ) / 2)
  have hp : 0 ≤ p := Real.rpow_nonneg ht.1.le _
  let N (w : List (Fin 2)) := ‖covariantDerivativeWord (higgsAct S) (B t) (u t) w x‖
  let W (w : List (Fin 2)) := ⨆ s ∈ Ioc (0 : ℝ) T,
    ENNReal.ofReal (s ^ ((((j : ℕ) : ℝ) + κ) / 2)) *
      ⨆ y : Torus2, ‖covariantDerivativeWord (higgsAct S) (B s) (u s) w y‖ₑ
  have hW (w : List (Fin 2)) : ENNReal.ofReal (p * N w) ≤ W w := by
    rw [ENNReal.ofReal_mul hp, show ENNReal.ofReal (N w) = _ from ofReal_norm _]
    exact le_iSup_of_le t (le_iSup_of_le ht (mul_le_mul' le_rfl
      (le_iSup (fun y => ‖covariantDerivativeWord (higgsAct S) (B t) (u t) w y‖ₑ) x)))
  have hSum (words : List (List (Fin 2))) :
      ENNReal.ofReal (p * (words.map N).sum) ≤ (words.map W).sum := by
    induction words with
    | nil => simp
    | cons w words ih =>
      have hn : 0 ≤ (words.map N).sum := List.sum_nonneg (by
        intro y hy
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        exact norm_nonneg _)
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ENNReal.ofReal_add (mul_nonneg hp (show 0 ≤ N w from norm_nonneg _)) (mul_nonneg hp hn)]
      exact add_le_add (hW w) ih
  exact (hSum (covariantDerivativeWords j)).trans (le_iSup
    (fun i : Fin 3 => ((covariantDerivativeWords (i : ℕ)).map fun w =>
      ⨆ s ∈ Ioc (0 : ℝ) T, ENNReal.ofReal (s ^ ((((i : ℕ) : ℝ) + κ) / 2)) *
        ⨆ y : Torus2, ‖covariantDerivativeWord (higgsAct S) (B s) (u s) w y‖ₑ).sum) j)

private theorem linearHiggsNorm_le_four_mul_of_pointwise_jets (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → V} {D : ℝ≥0∞}
    (h : ∀ (j : Fin 3) (t : ℝ), t ∈ Ioc 0 T → ∀ x : Torus2,
      ENNReal.ofReal (t ^ ((((j : ℕ) : ℝ) + κ) / 2) *
        deterministicForceJetSize (higgsAct S) (B t) (u t) x j) ≤ D) :
    deterministicLinearHiggsNorm S B T κ u ≤ 4 * D := by
  unfold deterministicLinearHiggsNorm
  refine iSup_le fun j => (List.sum_le_sum (g := fun _ => D) fun w hw => ?_).trans ?_
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg ht.1.le _))).trans (h j t ht x)
    apply List.single_le_sum _ _ (List.mem_map_of_mem hw)
    intro y hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _
  · have hLength : (covariantDerivativeWords (j : ℕ)).length ≤ 4 := by
      fin_cases j <;> decide
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hLength) le_rfl

/-- Internal (L6877–6915). Subtract the homogeneous propagations and bound the
force using the class-τ Higgs norm before applying the class-κ output weight. -/
theorem exists_regularHiggsContinuityNorm_le_of_weight (S : YMHSetting n 𝔤 V) {κ σ τ r : ℝ}
    (hκ : 0 < κ) (hκτ : κ ≤ τ) (hτσ : τ ≤ σ) (hσ : σ < 1 / 2) (hr : 1 ≤ r)
    (hκr : 1 / r ≤ κ / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T → T ≤ 1 →
      ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
        {H L Lreg : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
      IsDeterministicBackground S σ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
      IsHiggsDataSplit r H₀ h₀ Hrough₀ →
      IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
      IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Lreg →
      deterministicContinuityNorm (higgsAct S) B T κ L < ⊤ →
      let F := fun t => curvature S (B t)
      let M := deterministicContinuityNorm (oneFormAct S.bracket) B T 0 C
      let P := deterministicContinuityNorm (higgsAct S) B T τ H
      M < ⊤ → P < ⊤ →
      deterministicContinuityNorm (higgsAct S) B T κ (regularHiggs H L) ≤
        ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1) ^ 2 *
          (ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume +
            P * ENNReal.ofReal (T ^ ((1 + κ - τ) / 2)) * M *
              (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M) +
            ENNReal.ofReal (T ^ (1 - 3 * τ / 2 + κ / 2)) * P ^ 3) := by
  have hκσ := hκτ.trans hτσ
  have hτ := hκ.trans_le hκτ
  have hσ₀ := hτ.trans_le hτσ
  have hτ' := hτσ.trans_lt hσ
  obtain ⟨Kreg, hKreg, hRegular⟩ := exists_deterministicLinearHiggsNorm_regular_le_of_weight S
  obtain ⟨Kword, hKword, hWords⟩ := exists_scalar_zeroTrace_terminal_words_le S
  obtain ⟨Kforce, hKforce, hForce⟩ := exists_deterministicTerminalForces_le S hτ hτ'
  let K := 4 * (Kreg + 4 * (Kword * Kforce))
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro T hT hT₁ B₀ B C H L Lreg H₀ Hrough₀ h₀ hB hSol hSplit hL hLreg _ F M P hM hP
  have hFlow := hB.1.2.1
  obtain ⟨_, hC, hH, _, hHtrace⟩ := (isDeterministicSystemSol_iff_isExpanded S hFlow).mp hSol
  let act := higgsAct S
  let G (t : ℝ) := deterministicHiggsForce S (B t) (C t) (H t)
  let u := regularHiggs H L - Lreg
  have hR := forcedHiggs_sub_homogeneous S hFlow (G := G) hH hL.1
  have hu := forcedHiggs_sub_homogeneous S hFlow hR hLreg.1
  have hUsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × (Fin 2 → ℝ) => u z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) := hu.1
  have hG := contDiffOn_higgsForce_lift S hFlow.1 hC.1 hH.1
  have hκ₂ : κ ≤ 2 := by linarith
  have huTrace : HasWeakInitialTrace T u (0 : TestDual V) := by
    have hTrace := hasWeakInitialTrace_sub_of_smooth (hasWeakInitialTrace_sub_of_smooth hHtrace
      (higgsPropagation_hasWeakInitialTrace S hκ hκ₂ hT hL) hH.1 hL.1.1)
      (higgsPropagation_hasWeakInitialTrace S hκ hκ₂ hT hLreg) hR.1 hLreg.1.1
    simpa only [u, regularHiggs, sub_self] using hTrace
  have hSmooth (t : ℝ) (ht : t ∈ Ioc 0 T) : ContDiff ℝ 1 (B t ∘ torusProj) ∧
      ContDiff ℝ 2 (C t ∘ torusProj) ∧ ContDiff ℝ 2 (H t ∘ torusProj) :=
    ⟨contDiff_torusLift_slice (hFlow.1.of_le (by simp)) ht,
      contDiff_torusLift_slice (hC.1.of_le (by simp)) ht,
      contDiff_torusLift_slice (hH.1.of_le (by simp)) ht⟩
  have hJets (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      deterministicForceJetSize (oneFormAct S.bracket) (B t) (C t) x j ≤
        M.toReal * t ^ (-(j : ℝ) / 2) ∧
      deterministicForceJetSize act (B t) (H t) x j ≤ P.toReal * t ^ (-((j : ℝ) + τ) / 2) := by
    refine ⟨?_, forceJet_le_of_finite_continuityNorm act hT hFlow.1 hH.1 hP.ne hj ht x⟩
    simpa only [add_zero] using
      forceJet_le_of_finite_continuityNorm (oneFormAct S.bracket) hT hFlow.1 hC.1
        hM.ne hj ht x
  -- The propagation hypotheses already bound the homogeneous terms at order zero.
  have huSize : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ioc 0 T, ∀ x, ‖u t x‖ ≤ D * t ^ (-(σ / 2)) := by
    obtain ⟨A, hA⟩ := hL.2.2
    obtain ⟨D, hD⟩ := hLreg.2.2
    refine ⟨P.toReal + (max A 0 + max D 0), by positivity, fun t ht x => ?_⟩
    have hWeight {a : ℝ} (ha : a ≤ σ) : t ^ (-(a / 2)) ≤ t ^ (-(σ / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 (ht.2.trans hT₁) (by linarith)
    have hHt : ‖H t x‖ ≤ P.toReal * t ^ (-(τ / 2)) := by
      simpa only [Nat.cast_zero, zero_add, neg_div, deterministicForceJetSize_zero_eq_norm] using
        (hJets 0 (by decide) t ht x).2
    have hHt' := hHt.trans (mul_le_mul_of_nonneg_left (hWeight hτσ) ENNReal.toReal_nonneg)
    have hLt := (le_mul_rpow_neg_of_weighted_le ht.1 ((hA t ht x).trans (le_max_left A 0))).trans
      (mul_le_mul_of_nonneg_left (hWeight hκσ) (le_max_right A 0))
    have hLrt := (le_mul_rpow_neg_of_weighted_le ht.1 ((hD t ht x).trans (le_max_left D 0))).trans
      (mul_le_mul_of_nonneg_left (hWeight hκσ) (le_max_right D 0))
    exact ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hHt' hLt)) hLrt)).trans_eq (by ring)
  obtain ⟨D, hD, hSize⟩ := huSize
  obtain ⟨A, hA, hGsize⟩ := exists_higgsForce_power_bound S hτ' hT₁
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg hSmooth hJets
  obtain ⟨E, _, hDecay⟩ := exists_deterministicForcedHiggs_uniformDecay_of_weakZero S
    hσ₀ hσ hT hT₁ (β := (1 + τ) / 2) (by linarith) (by linarith) hD hA
    hB hu hG huTrace hSize hGsize
  have huZero :=
    hasUniformZeroInitialTrace_of_power_bound (lt_min (by linarith) (by linarith)) hDecay
  have hTerminal := hWords hT hT₁ hFlow hu hG huZero
    ((deterministicBackground_losses_lt_top S (C₀ := 0) hσ₀ hσ hT hT₁ hB).1 1)
  let Q := (1 + curvNorm S B F 0 T 1) ^ 2
  let Rreg := ENNReal.ofReal (T ^ (κ / 2 - 1 / r)) * eLpNorm h₀ (ENNReal.ofReal r) volume
  let Rforce := P * ENNReal.ofReal (T ^ ((1 + κ - τ) / 2)) * M *
      (1 + ENNReal.ofReal (T ^ (1 / 2 : ℝ)) * M) +
    ENNReal.ofReal (T ^ (1 - 3 * τ / 2 + κ / 2)) * P ^ 3
  have hForcing (b : ℝ) (hb : b ∈ Ioc 0 T) :
      ENNReal.ofReal (b ^ (κ / 2)) * terminalForcingNorm act B G 0 b 2 ≤
        ENNReal.ofReal Kforce * Rforce := by
    have hb₀ := hb.1
    have hSlab : Ioo (0 : ℝ) b ⊆ Ioc 0 T := fun _ ht => ⟨ht.1, ht.2.le.trans hb.2⟩
    have hBound := (hForce (a := 0) (b := b) (M := M.toReal) (P := P.toReal) le_rfl hb₀
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (fun t ht => hSmooth t (hSlab ht))
      (fun j hj t ht x => hJets j hj t (hSlab ht) x)).2
    let profile (t : ℝ) := P.toReal * t ^ ((1 + κ - τ) / 2) * M.toReal *
      (1 + t ^ (1 / 2 : ℝ) * M.toReal) + t ^ (1 - 3 * τ / 2 + κ / 2) * P.toReal ^ 3
    have hProfile : ENNReal.ofReal (profile T) = Rforce := by
      simp (disch := positivity) only [profile, Rforce, ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_pow, ENNReal.ofReal_toReal hM.ne, ENNReal.ofReal_toReal hP.ne,
        ENNReal.ofReal_one]
    refine (mul_le_mul' le_rfl hBound).trans ?_
    rw [← hProfile, ENNReal.ofReal_mul hKforce.le, ← mul_left_comm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb₀.le _)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have hMixed : b ^ (κ / 2) * b ^ ((1 - τ) / 2) = b ^ ((1 + κ - τ) / 2) := by
      rw [← Real.rpow_add hb₀, show κ / 2 + (1 - τ) / 2 = (1 + κ - τ) / 2 by ring]
    have hQuadratic : b ^ (κ / 2) * b ^ (1 - τ / 2) =
        b ^ ((1 + κ - τ) / 2) * b ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hb₀, ← Real.rpow_add hb₀]
      congr 1
      ring
    have hCubic : b ^ (κ / 2) * b ^ (1 - 3 * τ / 2) = b ^ (1 - 3 * τ / 2 + κ / 2) := by
      rw [← Real.rpow_add hb₀, add_comm (κ / 2)]
    calc
      _ = profile b := by
        dsimp only [profile]
        linear_combination
          M.toReal * P.toReal * hMixed + M.toReal ^ 2 * P.toReal * hQuadratic +
            P.toReal ^ 3 * hCubic
      _ ≤ profile T := by
        have hp := Real.rpow_le_rpow hb₀.le hb.2 (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        have hq := Real.rpow_le_rpow hb₀.le hb.2 (show 0 ≤ (1 + κ - τ) / 2 by linarith)
        have hc := Real.rpow_le_rpow hb₀.le hb.2 (show 0 ≤ 1 - 3 * τ / 2 + κ / 2 by linarith)
        dsimp only [profile]
        gcongr
  have hRemainder : deterministicLinearHiggsNorm S B T κ u ≤
      4 * (ENNReal.ofReal Kword * Q * (ENNReal.ofReal Kforce * Rforce)) := by
    refine linearHiggsNorm_le_four_mul_of_pointwise_jets S fun j b hb x => ?_
    have hj := hTerminal b hb 2 (by decide) j (Nat.le_of_lt_succ j.isLt) x
    rw [add_div, Real.rpow_add hb.1, mul_comm (b ^ (((j : ℕ) : ℝ) / 2)) (b ^ (κ / 2)),
      mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hb.1.le (κ / 2))]
    calc
      _ ≤ ENNReal.ofReal (b ^ (κ / 2)) *
          (ENNReal.ofReal Kword * Q * terminalForcingNorm act B G 0 b 2) :=
        mul_le_mul' le_rfl hj
      _ = ENNReal.ofReal Kword * Q *
          (ENNReal.ofReal (b ^ (κ / 2)) * terminalForcingNorm act B G 0 b 2) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (hForcing b hb)
  have hRegBound : deterministicLinearHiggsNorm S B T κ Lreg ≤ ENNReal.ofReal Kreg * Q * Rreg := by
    have he := hRegular hκ hκσ hσ hT hT₁ hr hκr hFlow
      (exists_weighted_covDiv_le_of_background S hB) hSplit.1 hSplit.2.1 hLreg
    refine he.trans_eq ?_
    rw [ENNReal.ofReal_mul hKreg.le]
    dsimp only [Q, Rreg]
    ac_rfl
  have hAdd := deterministicLinearHiggsNorm_add_le (κ := κ) S hT hFlow hLreg.1.1 hUsmooth
  have hEq : Lreg + u = regularHiggs H L := by dsimp only [u]; abel
  rw [hEq] at hAdd
  simp only [add_assoc]
  change deterministicContinuityNorm act B T κ (regularHiggs H L) ≤
    ENNReal.ofReal K * Q * (Rreg + Rforce)
  calc
    _ ≤ 4 * deterministicLinearHiggsNorm S B T κ (regularHiggs H L) :=
      continuityNorm_le_four_mul_linearNorm S hT hFlow hR.1
    _ ≤ 4 * (ENNReal.ofReal Kreg * Q * Rreg +
        4 * (ENNReal.ofReal Kword * Q * (ENNReal.ofReal Kforce * Rforce))) :=
      mul_le_mul' le_rfl (hAdd.trans (add_le_add hRegBound hRemainder))
    _ ≤ _ := by
      simp (disch := positivity) only [K, ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_ofNat]
      calc
        _ = 4 * (Q * (ENNReal.ofReal Kreg * Rreg +
            (4 * (ENNReal.ofReal Kword * ENNReal.ofReal Kforce)) * Rforce)) := by ring
        _ ≤ 4 * (Q * ((ENNReal.ofReal Kreg + 4 *
            (ENNReal.ofReal Kword * ENNReal.ofReal Kforce)) * (Rreg + Rforce))) := by
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
          rw [mul_add _ Rreg Rforce]
          exact add_le_add (mul_le_mul' le_self_add le_rfl) (mul_le_mul' le_add_self le_rfl)
        _ = _ := by ring

end YangMillsGlobal.Proofs
