/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.YMFlow.FlatHeat.TorusKernel

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.RoughStartScalarDomination
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup

/-! # Zeroth-order `L^r → L^∞` smoothing for rough-start scalar propagation

Internal (L8694–8720). For `0 < t ≤ 1` and `1 ≤ r < ∞` the flat heat row satisfies
`∫ p_t(x - y) ‖f y‖ dy ≤ C t^{-1/r} ‖f‖_{L^r}`, with `C` independent of `r`. Route: the
small-time Gaussian bound gives `p_t ≤ C/t`; with mass one this bounds the `L^q` row norm
by `(C/t)^{1/r}`; then Hölder. Combined with the flat heat domination of rough-start
scalar propagation, this gives `‖v(t,x)‖ ≤ C t^{-1/r} ‖f‖_{L^r}`. -/

public section

open Filter MeasureTheory Set

namespace YangMillsGlobal

/-- Sup bound of the flat kernel for `0 < t ≤ 1`, from the global Gaussian bound. -/
theorem exists_torusHeatKernel_le_div_of_le_one :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ z : Torus2,
      torusHeatKernel t z ≤ C / t := by
  obtain ⟨C₀, hC₀, hG⟩ := Proofs.exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨max 1 C₀, le_max_left _ _, fun {t} ht ht₁ z => ?_⟩
  have hexp : Real.exp (-‖z‖ ^ 2 / (8 * t)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h8 : 0 < 8 * t := by positivity
    rw [div_le_iff₀ h8, zero_mul]
    linarith [sq_nonneg ‖z‖]
  calc
    torusHeatKernel t z ≤ C₀ * Real.exp (-‖z‖ ^ 2 / (8 * t)) / t := hG ht ht₁ z
    _ ≤ C₀ / t := div_le_div_of_nonneg_right (mul_le_of_le_one_right hC₀.le hexp) ht.le
    _ ≤ max 1 C₀ / t := div_le_div_of_nonneg_right (le_max_right _ _) ht.le

/-- Each translated row of the flat kernel has mass one. -/
private theorem integral_torusHeatKernel_row {t : ℝ} (ht : 0 < t) (x : Torus2) :
    (∫ y, torusHeatKernel t (x - y)) = 1 := by
  rw [integral_sub_left_eq_self (fun z : Torus2 => torusHeatKernel t z) volume x]
  exact integral_torusHeatKernel ht

/-- Internal (L8694–8720, zeroth-order `L^r → L^∞` flat smoothing). One constant serves
all `1 ≤ r < ∞` and `0 < t ≤ 1`. -/
theorem exists_integral_torusHeatKernel_smul_norm_le_rpow :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ},
      1 ≤ r → ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ {f : Torus2 → E}, MemLp f (ENNReal.ofReal r) →
        ∀ x : Torus2,
        (∫ y, torusHeatKernel t (x - y) • ‖f y‖) ≤
          C * t ^ (-(1 / r)) * (∫ y, ‖f y‖ ^ r) ^ (1 / r) := by
  obtain ⟨C, hC, hsup⟩ := exists_torusHeatKernel_le_div_of_le_one
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C, hC, ?_⟩
  intro E _ _ r hr t ht ht₁ f hf x
  simp only [smul_eq_mul]
  let K (y : Torus2) := torusHeatKernel t (x - y)
  have hK : Continuous K :=
    (continuous_torusHeatKernel ht).comp (continuous_const.sub continuous_id)
  have hK₀ (y : Torus2) : 0 < K y := torusHeatKernel_pos ht _
  have hK_le (y : Torus2) : K y ≤ C / t := hsup ht ht₁ _
  have hKint : Integrable K :=
    hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmass : (∫ y, K y) = 1 := integral_torusHeatKernel_row ht x
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hCt : 0 ≤ C / t := div_nonneg hC₀.le ht.le
  have hfr : Integrable (fun y => ‖f y‖ ^ r) := by
    simpa only [ENNReal.toReal_ofReal hr₀.le] using hf.integrable_norm_rpow'
  have hgr₀ : 0 ≤ ∫ y, ‖f y‖ ^ r := integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hgLp := hf.norm
  have hfactor : (C / t) ^ (1 / r) ≤ C * t ^ (-(1 / r)) := by
    have hCr : C ^ (1 / r) ≤ C := by
      conv_rhs => rw [← Real.rpow_one C]
      exact Real.rpow_le_rpow_of_exponent_le hC ((div_le_iff₀ hr₀).2 (by linarith))
    rw [Real.div_rpow hC₀.le ht.le, Real.rpow_neg ht.le, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hCr (inv_nonneg.mpr (Real.rpow_nonneg ht.le _))
  have hmain : (∫ y, K y * ‖f y‖) ≤ (C / t) ^ (1 / r) * (∫ y, ‖f y‖ ^ r) ^ (1 / r) := by
    rcases hr.eq_or_lt with hr1 | hr1
    · -- endpoint `r = 1`: sup bound times the `L¹` norm
      subst hr1
      have hg1 : Integrable (fun y => ‖f y‖) := by simpa only [Real.rpow_one] using hfr
      simp only [div_one, Real.rpow_one]
      calc
        (∫ y, K y * ‖f y‖) ≤ ∫ y, C / t * ‖f y‖ :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun y => mul_nonneg (hK₀ y).le (norm_nonneg (f y)))
            (hg1.const_mul _)
            (Eventually.of_forall fun y =>
              mul_le_mul_of_nonneg_right (hK_le y) (norm_nonneg (f y)))
        _ = C / t * ∫ y, ‖f y‖ := integral_const_mul _ _
    · -- `1 < r`: row `L^q` norm by interpolating sup and mass, then Hölder
      let q := Real.conjExponent r
      have hrq : r.HolderConjugate q := Real.HolderConjugate.conjExponent hr1
      have hKtop : MemLp K ⊤ :=
        hK.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) volume
      have hKq : MemLp K (ENNReal.ofReal q) := hKtop.mono_exponent le_top
      have hpow : (∫ y, K y ^ q) ≤ (C / t) ^ (q - 1) := by
        calc
          _ ≤ ∫ y, (C / t) ^ (q - 1) * K y := by
            refine integral_mono
              ((hK.rpow_const (fun _ => Or.inr hrq.symm.nonneg)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (hKint.const_mul _) ?_
            intro y
            calc
              K y ^ q = K y ^ (q - 1) * K y := by
                rw [← Real.rpow_add_one (hK₀ y).ne', sub_add_cancel]
              _ ≤ _ := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (hK₀ y).le (hK_le y) (sub_nonneg.mpr hrq.symm.lt.le))
                (hK₀ y).le
          _ = _ := by rw [integral_const_mul, hmass, mul_one]
      have hroot : (∫ y, K y ^ q) ^ (1 / q) ≤ (C / t) ^ (1 / r) := by
        have hexp : (q - 1) * (1 / q) = 1 / r := by
          rw [sub_mul, one_mul, mul_one_div_cancel hrq.symm.ne_zero, one_div, one_div,
            hrq.symm.one_sub_inv]
        calc
          _ ≤ ((C / t) ^ (q - 1)) ^ (1 / q) :=
            Real.rpow_le_rpow (integral_nonneg fun y => Real.rpow_nonneg (hK₀ y).le _) hpow
              hrq.symm.one_div_nonneg
          _ = _ := by rw [← Real.rpow_mul hCt, hexp]
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hrq.symm
        (Eventually.of_forall fun y => (hK₀ y).le)
        (Eventually.of_forall fun y => norm_nonneg (f y)) hKq hgLp
      exact hholder.trans (mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hgr₀ _))
  exact hmain.trans (mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hgr₀ _))

section Propagation

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L8694–8720): rough-start scalar propagation with `L^r` integrable data obeys
`‖v(t,x)‖ ≤ C t^{-1/r} ‖f‖_{L^r}` for `0 < t ≤ min T 1`, with `C` uniform in `r ≥ 1`. -/
theorem exists_norm_le_rpow_of_isCovHeatPropagation_of_integrable (S : YMHSetting n 𝔤 V)
    {κ T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hκ : 0 < κ) (hκ' : κ < 1 / 2) (hT : 0 < T) (hB : IsYMFlowOn S (Ioc 0 T) B)
    (hDF : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, ∀ x : Torus2,
      t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r : ℝ}, 1 ≤ r → ∀ {f : Torus2 → V}, MemLp f (ENNReal.ofReal r) →
      ∀ {v₀ : TestDual V}, IsRepresentedBy v₀ f →
      ∀ {v : ℝ → Torus2 → V},
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B v₀ v →
        ∀ {t : ℝ}, t ∈ Ioc 0 T → t ≤ 1 → ∀ x : Torus2,
          ‖v t x‖ ≤ C * t ^ (-(1 / r)) * (∫ y, ‖f y‖ ^ r) ^ (1 / r) := by
  obtain ⟨C, hC, hL⟩ := exists_integral_torusHeatKernel_smul_norm_le_rpow
  refine ⟨C, hC, ?_⟩
  intro r hr f hf v₀ hrep v hv t ht ht₁ x
  have hp : 1 ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  exact (norm_le_torusHeatKernel_convolution_of_isCovHeatPropagation_of_integrable
    S hκ hκ' hT hB hDF (hf.integrable hp) hrep hv ht x).trans
      (hL hr ht.1 ht₁ hf x)

end Propagation

end YangMillsGlobal

end
