/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Deterministic.ConnectionCorrection
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Gauge.IsSmoothGauge
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.TorusProj
public import YangMillsGlobal.Gauge.MatrixGaugeAction
public import YangMillsGlobal.Heat.CovariantRegularity
public import YangMillsGlobal.YMFlow.RoughComparison

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Heat.BackwardRegularity
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.InvNorm.GaugeInvariance
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SYMHEps.CoefficientGrowth
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureEnergy
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureGradientBound
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Squared curvature energy under a perturbation

Internal helpers for `e:F_BS_expansion` in `Yang-Mills_Global.tex` L7352–7355.
The pointwise split is `curvature_add_connection` at `(0, 1)`. Also the gauge split, curl and
bracket pairings and the Young step of `le:F_BS_expansion` (L7336–7411), and the quartic and
Minkowski expansions used by `mid2` and `mid3` (L7436, L7490–7503). The Higgs current time norms
are controlled by dissipation (L7534–7542).
-/

public section
open MeasureTheory

namespace YangMillsGlobal
variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal squared-norm expansion for continuous fields on the two-torus. -/
private theorem integral_norm_add_add_sq_of_continuous {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g h : Torus2 → E}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    (∫ x, ‖f x + (g x + h x)‖ ^ 2) =
      (∫ x, ‖f x‖ ^ 2) + 2 * (∫ x, inner ℝ (f x) (g x))
        + 2 * (∫ x, inner ℝ (f x) (h x)) + (∫ x, ‖g x + h x‖ ^ 2) := by
  have hbase : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hcross {u : Torus2 → E} (hu : Continuous u) :
      Integrable (fun x => 2 * inner ℝ (f x) (u x)) volume :=
    (continuous_const.mul (hf.inner hu)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hrest : Integrable (fun x => ‖g x + h x‖ ^ 2) volume :=
    ((hg.add hh).norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = ∫ x, ‖f x‖ ^ 2 + 2 * inner ℝ (f x) (g x) + 2 * inner ℝ (f x) (h x)
          + ‖g x + h x‖ ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [norm_add_sq_real, inner_add_right]
        ring
    _ = _ := by
      have hsum := integral_add ((hbase.add (hcross hg)).add (hcross hh)) hrest
      have hcrossSum := integral_add (hbase.add (hcross hg)) (hcross hh)
      simp only [Pi.add_apply] at hsum hcrossSum
      rw [hsum, hcrossSum, integral_add hbase (hcross hg),
        integral_const_mul, integral_const_mul]

/-- Internal squared `L²` curvature expansion from `Yang-Mills_Global.tex` L7352–7355. -/
theorem integral_norm_curvature_add_sq (S : YMHSetting n 𝔤 V) {B C : Torus2 → OneFormVal 𝔤}
    (hB : ContDiff ℝ 1 (B ∘ torusProj)) (hC : ContDiff ℝ 1 (C ∘ torusProj)) :
    (∫ x, ‖curvature S (fun y => B y + C y) x 0 1‖ ^ 2) =
      (∫ x, ‖curvature S B x 0 1‖ ^ 2)
        + 2 * (∫ x, inner ℝ (curvature S B x 0 1)
            (covD S.bracket B 0 (fun y => C y 1) x - covD S.bracket B 1 (fun y => C y 0) x))
        + 2 * (∫ x, inner ℝ (curvature S B x 0 1) (S.bracket (C x 0) (C x 1)))
        + (∫ x, ‖(covD S.bracket B 0 (fun y => C y 1) x - covD S.bracket B 1 (fun y => C y 0) x)
            + S.bracket (C x 0) (C x 1)‖ ^ 2) := by
  let curl (x : Torus2) :=
    covD S.bracket B 0 (fun y => C y 1) x - covD S.bracket B 1 (fun y => C y 0) x
  let commutator (x : Torus2) := S.bracket (C x 0) (C x 1)
  have hcomponent {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
      (j : Fin 2) : ContDiff ℝ 1 ((fun y => A y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp hA
  have hcurl : Continuous curl :=
    (continuous_covD_bracket S hB (hcomponent hC 1) 0).sub
      (continuous_covD_bracket S hB (hcomponent hC 0) 1)
  have hCcontinuous (j : Fin 2) : Continuous (fun y => C y j) :=
    continuous_of_continuous_comp_torusProj (hcomponent hC j).continuous
  have hcommutator : Continuous commutator :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hCcontinuous 0)).clm_apply
      (hCcontinuous 1)
  calc
    _ = ∫ x, ‖curvature S B x 0 1 + (curl x + commutator x)‖ ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        have hsplit := curvature_add_connection S
          (fun j => (hcomponent hB j).differentiable one_ne_zero)
          (fun j => (hcomponent hC j).differentiable one_ne_zero) x 0 1
        change curvature S (fun y => B y + C y) x 0 1 =
          curvature S B x 0 1 + curl x + commutator x at hsplit
        dsimp only
        rw [hsplit, add_assoc]
    _ = _ := integral_norm_add_add_sq_of_continuous
      (continuous_curvature_zero_one S hB) hcurl hcommutator

private theorem retention_cube_le_of_le_envelope {t e κ K Xt R H : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hexp : 3 * e + κ ≤ 1)
    (hK : 0 ≤ K) (hXt : Xt ≤ K * t ^ (-e)) (hR : R ≤ K * t ^ (-e))
    (hH : 0 ≤ H) (hsum : H ≤ Xt + R) :
    H ^ 3 ≤ (2 * K) ^ 3 * t ^ (-1 + κ) := by
  calc
    H ^ 3 ≤ (2 * K * t ^ (-e)) ^ 3 := by
      apply pow_le_pow_left₀ hH
      linarith only [hXt, hR, hsum]
    _ = (2 * K) ^ 3 * t ^ (-e * 3) := by
      have hcube : (t ^ (-e)) ^ 3 = t ^ (-e * 3) := by
        simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast ht.le (-e) 3).symm
      rw [mul_pow, hcube]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)) (by positivity)

private theorem cube_add_le_cube_add_mixed {X R : ℝ}
    (hX : 0 ≤ X) (hR : 0 ≤ R) (hRX : R ≤ X) :
    (X + R) ^ 3 ≤ X ^ 3 + 7 * X ^ 2 * R := by
  have hdiff := sub_nonneg.mpr hRX
  nlinarith only [mul_nonneg hdiff (mul_nonneg hX hR), mul_nonneg hdiff (sq_nonneg R)]

private theorem retention_cube_mixed_term_le {t e κ c K X : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c) (hK : 0 ≤ K) (hX : 0 ≤ X)
    (hexp : 5 / 3 * e + κ ≤ 1 / 3) :
    7 * K * X ^ 2 * t ^ (-e) ≤ c / 4 * X ^ 5 * t +
      (7 * K * ((28 * K / c) ^ (1 / 3 : ℝ)) ^ 2) * t ^ (-1 + κ) := by
  let A : ℝ := (28 * K / c) ^ (1 / 3 : ℝ)
  let p : ℝ := -(1 + e) / 3
  have hbase : 0 ≤ 28 * K / c := by positivity
  have hA : 0 ≤ A := Real.rpow_nonneg hbase _
  have htime : 0 ≤ t ^ p := Real.rpow_nonneg ht.le _
  change 7 * K * X ^ 2 * t ^ (-e) ≤ c / 4 * X ^ 5 * t + (7 * K * A ^ 2) * t ^ (-1 + κ)
  -- Above this threshold, the mixed term is bounded by one quarter of the decrease input.
  by_cases hlarge : A * t ^ p ≤ X
  · have hcube := pow_le_pow_left₀ (mul_nonneg hA htime) hlarge 3
    have hA_cube : A ^ 3 = 28 * K / c := by
      dsimp [A]
      rw [← Real.rpow_mul_natCast hbase]
      norm_num
    have htime_cube : (t ^ p) ^ 3 * t = t ^ (-e) := by
      calc
        _ = t ^ (p * 3) * t ^ (1 : ℝ) := by
          have hcube_time : (t ^ p) ^ 3 = t ^ (p * 3) := by
            simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast ht.le p 3).symm
          rw [hcube_time, Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add ht]
          congr 1
          dsimp [p]
          ring
    have habsorb : 28 * K * t ^ (-e) ≤ c * X ^ 3 * t := by
      calc
        _ = c * (A * t ^ p) ^ 3 * t := by
          rw [mul_pow, hA_cube, ← mul_assoc c, mul_assoc (c * (28 * K / c)), htime_cube,
            mul_comm c (28 * K / c), div_mul_cancel₀ _ hc.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube hc.le) ht.le
    calc
      _ = (X ^ 2 / 4) * (28 * K * t ^ (-e)) := by ring
      _ ≤ (X ^ 2 / 4) * (c * X ^ 3 * t) := mul_le_mul_of_nonneg_left habsorb (by positivity)
      _ = c / 4 * X ^ 5 * t := by ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hsquare := pow_le_pow_left₀ hX (le_of_not_ge hlarge) 2
    have htime_square : (t ^ p) ^ 2 * t ^ (-e) ≤ t ^ (-1 + κ) := by
      calc
        _ = t ^ (p * 2 - e) := by
          rw [← Real.rpow_mul_natCast ht.le, Nat.cast_ofNat, sub_eq_add_neg, Real.rpow_add ht]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by
          dsimp [p]
          linarith)
    calc
      _ ≤ 7 * K * (A * t ^ p) ^ 2 * t ^ (-e) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsquare (by positivity)) (Real.rpow_nonneg ht.le _)
      _ = (7 * K * A ^ 2) * ((t ^ p) ^ 2 * t ^ (-e)) := by rw [mul_pow]; ring
      _ ≤ (7 * K * A ^ 2) * t ^ (-1 + κ) := mul_le_mul_of_nonneg_left htime_square (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Internal real-number step used in the proof of `le:iteration_deterministic_bounds_mid3`
(L7481–7510), with `γ₂ = 3`. -/
theorem retention_cube_core {κ a c K : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hc : 0 < c) (hK : 1 ≤ K)
    (hsmall : 5 / 3 * (κ / 2 + 2 * a) + κ ≤ 1 / 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t X₀ Xt R H : ℝ, 0 < t → t ≤ 1 → 0 ≤ Xt → Xt ≤ X₀ →
      0 ≤ R → R ≤ K * t ^ (-(κ / 2 + 2 * a)) → 0 ≤ H → H ≤ Xt + R →
      (1 ≤ Xt → c * X₀ ^ 5 * t ≤ X₀ ^ 3 - Xt ^ 3) →
      H ^ 3 ≤ X₀ ^ 3 - 3 / 4 * (X₀ ^ 3 - Xt ^ 3) + C * t ^ (-1 + κ) := by
  let C₁ : ℝ := (2 * K) ^ 3
  let C₂ : ℝ := 7 * K * ((28 * K / c) ^ (1 / 3 : ℝ)) ^ 2
  have hK₀ : 0 ≤ K := by linarith
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro t X₀ Xt R H ht ht₁ hXt hXt₀ hR hrough hH hsum hdecrease
  let e := κ / 2 + 2 * a
  change R ≤ K * t ^ (-e) at hrough
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hexp : 5 / 3 * e + κ ≤ 1 / 3 := hsmall
  have hX₀ := hXt.trans hXt₀
  have htime : 0 ≤ t ^ (-1 + κ) := Real.rpow_nonneg ht.le _
  by_cases hsmall_Xt : Xt ≤ K * t ^ (-e)
  · have hexp_small : 3 * e + κ ≤ 1 := by linarith only [hexp, hκ]
    have hbound := retention_cube_le_of_le_envelope ht ht₁ hexp_small hK₀ hsmall_Xt hrough hH hsum
    have herror := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) htime
    linarith only [hbound, herror, show 0 ≤ X₀ ^ 3 by positivity, show 0 ≤ Xt ^ 3 by positivity]
  · have hlarge_Xt : K * t ^ (-e) ≤ Xt := le_of_not_ge hsmall_Xt
    have htime_ge_one := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (neg_nonpos.mpr he)
    have henvelope_ge_one : 1 ≤ K * t ^ (-e) := by
      simpa only [one_mul] using mul_le_mul hK htime_ge_one zero_le_one hK₀
    have hXt_ge_one := henvelope_ge_one.trans hlarge_Xt
    have hmix : Xt ^ 2 * R ≤ X₀ ^ 2 * (K * t ^ (-e)) :=
      mul_le_mul (pow_le_pow_left₀ hXt hXt₀ 2) hrough hR (sq_nonneg X₀)
    have hbound : H ^ 3 ≤ Xt ^ 3 + 7 * K * X₀ ^ 2 * t ^ (-e) := by
      calc
        _ ≤ (Xt + R) ^ 3 := pow_le_pow_left₀ hH hsum 3
        _ ≤ Xt ^ 3 + 7 * Xt ^ 2 * R :=
          cube_add_le_cube_add_mixed hXt hR (hrough.trans hlarge_Xt)
        _ ≤ _ := by nlinarith only [hmix]
    have habsorb := retention_cube_mixed_term_le ht ht₁ hc hK₀ hX₀ hexp
    have herror := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) htime
    linarith only [hbound, habsorb, herror, hdecrease hXt_ge_one]

private theorem dissipation_absorb_of_small_initial {a κ t X₀ G C : ℝ}
    (ht : 0 < t) (ht₁ : t ≤ 1) (hexp : 10 * a + 4 / 5 + κ ≤ 1) (hC : 0 ≤ C)
    (hquartic : 4 * G ≤ X₀ ^ (4 : ℝ)) (hsmall : X₀ ^ (4 : ℝ) ≤ C * t ^ (-4 / 5 : ℝ)) :
    t ^ (-10 * a) * G ≤ C / 4 * t ^ (-1 + κ) := by
  have hG : G ≤ C * t ^ (-4 / 5 : ℝ) / 4 := by linarith
  calc
    _ ≤ t ^ (-10 * a) * (C * t ^ (-4 / 5 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg ht.le _)
    _ = C / 4 * t ^ (-10 * a + -4 / 5) := by rw [Real.rpow_add ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)) (by positivity)

private theorem dissipation_absorb_of_final_le_half {γ ε w X₀ Xt G : ℝ}
    (hγ : 4 < γ) (hε : 0 ≤ ε) (hw : 0 ≤ w) (hX₀ : 0 ≤ X₀) (hXt : 0 ≤ Xt)
    (hhalf : Xt ≤ (1 / 2 : ℝ) * X₀) (hquartic : 4 * G ≤ X₀ ^ (4 : ℝ))
    (hweight : w ≤ (4 * (ε * (1 - (1 / 2 : ℝ) ^ γ))) * X₀ ^ (γ - 4)) :
    w * G ≤ ε * (X₀ ^ γ - Xt ^ γ) := by
  have hG : G ≤ X₀ ^ (4 : ℝ) / 4 := by linarith
  have hhalf_pow : Xt ^ γ ≤ (1 / 2 : ℝ) ^ γ * X₀ ^ γ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hX₀]
    exact Real.rpow_le_rpow hXt hhalf (by linarith)
  have hpower : X₀ ^ (γ - 4) * X₀ ^ (4 : ℝ) = X₀ ^ γ := by
    rw [← Real.rpow_add_of_nonneg hX₀ (sub_nonneg.mpr hγ.le) (by norm_num : (0 : ℝ) ≤ 4),
      sub_add_cancel]
  calc
    _ ≤ w * (X₀ ^ (4 : ℝ) / 4) := mul_le_mul_of_nonneg_left hG hw
    _ ≤ (4 * (ε * (1 - (1 / 2 : ℝ) ^ γ)) * X₀ ^ (γ - 4)) * (X₀ ^ (4 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = ε * ((1 - (1 / 2 : ℝ) ^ γ) * X₀ ^ γ) := by rw [← hpower]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hhalf_pow]) hε

private theorem dissipation_absorb_of_half_le_final {γ ε w X₀ Xt G : ℝ}
    (hγ : 4 < γ) (hε : 0 ≤ ε) (hX₀ : 0 ≤ X₀) (hG : 0 ≤ G)
    (hhalf : (1 / 2 : ℝ) * X₀ ≤ Xt)
    (hdissipation : γ * Xt ^ (γ - 4) * G ≤ X₀ ^ γ - Xt ^ γ)
    (hweight : w ≤ (ε * γ * (1 / 2 : ℝ) ^ (γ - 4)) * X₀ ^ (γ - 4)) :
    w * G ≤ ε * (X₀ ^ γ - Xt ^ γ) := by
  have hγ₀ : 0 ≤ γ := by linarith
  have hhalf_pow : (1 / 2 : ℝ) ^ (γ - 4) * X₀ ^ (γ - 4) ≤ Xt ^ (γ - 4) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hX₀]
    exact Real.rpow_le_rpow (by positivity) hhalf (by linarith)
  calc
    _ ≤ (ε * γ * (1 / 2 : ℝ) ^ (γ - 4) * X₀ ^ (γ - 4)) * G :=
      mul_le_mul_of_nonneg_right hweight hG
    _ ≤ (ε * γ * Xt ^ (γ - 4)) * G := by
      rw [mul_assoc (ε * γ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hhalf_pow (mul_nonneg hε hγ₀)) hG
    _ = ε * (γ * Xt ^ (γ - 4) * G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdissipation hε

/-- Internal real-number step used in the proof of `le:iteration_deterministic_bounds_mid4`
(L7528–7564), using the dissipation bounds at exponents `γ₁` and `4`. -/
theorem dissipation_absorb_core {γ₁ a κ ε : ℝ} (hγ : 4 < γ₁) (_ha : 0 ≤ a) (_hκ : 0 ≤ κ)
    (h1 : 10 * a ≤ (γ₁ - 4) / 5) (h2 : 10 * a + 4 / 5 + κ ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t X₀ Xt G : ℝ, 0 < t → t ≤ 1 → 0 ≤ Xt → Xt ≤ X₀ → 0 ≤ G →
      γ₁ * Xt ^ (γ₁ - 4) * G ≤ X₀ ^ γ₁ - Xt ^ γ₁ → 4 * G ≤ X₀ ^ (4 : ℝ) →
      t ^ (-10 * a) * G ≤ ε * (X₀ ^ γ₁ - Xt ^ γ₁) + C * t ^ (-1 + κ) := by
  have hgap : 0 < γ₁ - 4 := sub_pos.mpr hγ
  have hγpos : 0 < γ₁ := by linarith
  have hhalf_pow : (1 / 2 : ℝ) ^ γ₁ < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hγpos
  -- Use the smaller coefficient so the same threshold works in both absorption cases.
  let δ₁ : ℝ := 4 * (ε * (1 - (1 / 2 : ℝ) ^ γ₁))
  let δ₂ : ℝ := ε * γ₁ * (1 / 2 : ℝ) ^ (γ₁ - 4)
  let δ := min δ₁ δ₂
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]
    exact mul_pos (by norm_num) (mul_pos hε (sub_pos.mpr hhalf_pow))
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let Cstar : ℝ := δ⁻¹ ^ (4 / (γ₁ - 4))
  have hCstar : 0 < Cstar := Real.rpow_pos_of_pos (inv_pos.mpr hδ) _
  refine ⟨Cstar / 4, by positivity, ?_⟩
  intro t X₀ Xt G ht ht₁ hXt hXt₀ hG hdissipation hquartic
  have hX₀ := hXt.trans hXt₀
  by_cases hsmall : X₀ ^ (4 : ℝ) ≤ Cstar * t ^ (-4 / 5 : ℝ)
  · have hbound := dissipation_absorb_of_small_initial ht ht₁ h2 hCstar.le hquartic hsmall
    have hdecrease : 0 ≤ X₀ ^ γ₁ - Xt ^ γ₁ :=
      sub_nonneg.mpr (Real.rpow_le_rpow hXt hXt₀ hγpos.le)
    exact hbound.trans (le_add_of_nonneg_left (mul_nonneg hε.le hdecrease))
  · have hlarge : Cstar * t ^ (-4 / 5 : ℝ) ≤ X₀ ^ (4 : ℝ) := le_of_not_ge hsmall
    have hlarge_pow : δ⁻¹ * t ^ (-(γ₁ - 4) / 5) ≤ X₀ ^ (γ₁ - 4) := by
      calc
        _ = (Cstar * t ^ (-4 / 5 : ℝ)) ^ ((γ₁ - 4) / 4) := by
          rw [Real.mul_rpow hCstar.le (Real.rpow_nonneg ht.le _)]
          dsimp [Cstar]
          rw [← Real.rpow_mul (inv_nonneg.mpr hδ.le), ← Real.rpow_mul ht.le,
            show 4 / (γ₁ - 4) * ((γ₁ - 4) / 4) = 1 by field_simp,
            Real.rpow_one, show (-4 / 5 : ℝ) * ((γ₁ - 4) / 4) = -(γ₁ - 4) / 5 by ring]
        _ ≤ (X₀ ^ (4 : ℝ)) ^ ((γ₁ - 4) / 4) :=
          Real.rpow_le_rpow (mul_nonneg hCstar.le (Real.rpow_nonneg ht.le _)) hlarge (by positivity)
        _ = _ := by rw [← Real.rpow_mul hX₀, show 4 * ((γ₁ - 4) / 4) = γ₁ - 4 by ring]
    have hweight : t ^ (-10 * a) ≤ δ * X₀ ^ (γ₁ - 4) := by
      calc
        _ ≤ t ^ (-(γ₁ - 4) / 5) := Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by linarith)
        _ = δ * (δ⁻¹ * t ^ (-(γ₁ - 4) / 5)) := by rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge_pow hδ.le
    have habsorb : t ^ (-10 * a) * G ≤ ε * (X₀ ^ γ₁ - Xt ^ γ₁) := by
      by_cases hhalf : Xt ≤ (1 / 2 : ℝ) * X₀
      · exact dissipation_absorb_of_final_le_half hγ hε.le (Real.rpow_nonneg ht.le _)
          hX₀ hXt hhalf hquartic
          (hweight.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hX₀ _)))
      · exact dissipation_absorb_of_half_le_final hγ hε.le hX₀ hG (le_of_not_ge hhalf) hdissipation
          (hweight.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hX₀ _)))
    exact habsorb.trans (le_add_of_nonneg_right (by positivity))

private theorem retention_four_le_of_le_envelope {γ κ e K t Xt R Y : ℝ}
    (hγ : 0 < γ) (ht : 0 < t) (ht₁ : t ≤ 1) (hA : γ / 5 + κ ≤ 1) (hB : γ * e + κ ≤ 1)
    (hK : 0 ≤ K) (hY : 0 ≤ Y) (hsum : Y ≤ Xt + R)
    (hsmall : Xt ≤ K * t ^ (-1 / 5 : ℝ)) (hrough : R ≤ K * t ^ (-e)) :
    Y ^ γ ≤ (2 * K) ^ γ * t ^ (-1 + κ) := by
  let p := (-1 + κ) / γ
  have hsmall_exp : p ≤ -1 / 5 := (div_le_iff₀ hγ).mpr (by linarith only [hA])
  have hrough_exp : p ≤ -e := (div_le_iff₀ hγ).mpr (by linarith only [hB])
  have hXt := hsmall.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hsmall_exp) hK)
  have hR := hrough.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hrough_exp) hK)
  calc
    _ ≤ (2 * K * t ^ p) ^ γ := Real.rpow_le_rpow hY (by linarith only [hsum, hXt, hR]) hγ.le
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * K) (Real.rpow_nonneg ht.le _),
        ← Real.rpow_mul ht.le, show p * γ = -1 + κ from div_mul_cancel₀ _ hγ.ne']

private theorem retention_four_increment_le {γ X Y A : ℝ}
    (hγ₄ : 4 < γ) (hγ₅ : γ < 5) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ 2 * X)
    (hA : 0 ≤ A) (hquartic : Y ^ 4 ≤ X ^ 4 + A) :
    Y ^ γ ≤ X ^ γ + 3 * X ^ (γ - 4) * A := by
  have hγ : 0 ≤ γ := by linarith only [hγ₄]
  by_cases hle : Y ≤ X
  · exact (Real.rpow_le_rpow hY hle hγ).trans (le_add_of_nonneg_right (by positivity))
  have hlt : X ^ 4 < Y ^ 4 := pow_lt_pow_left₀ (lt_of_not_ge hle) hX (by decide)
  have hp : 1 ≤ γ / 4 := by linarith only [hγ₄]
  obtain ⟨z, hz, hslope⟩ :=
    exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (γ / 4)) (fun x => γ / 4 * x ^ (γ / 4 - 1))
      hlt (Real.continuous_rpow_const (by positivity)).continuousOn
      (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hp))
  have hrpow_four {x p : ℝ} (hx : 0 ≤ x) : (x ^ (4 : ℕ)) ^ p = x ^ (4 * p) := by
    rw [← Real.rpow_ofNat x 4, ← Real.rpow_mul hx]
  have hdiff : Y ^ γ - X ^ γ = (γ / 4 * z ^ (γ / 4 - 1)) * (Y ^ 4 - X ^ 4) := by
    have hs := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope
    rw [hrpow_four hY, hrpow_four hX, show 4 * (γ / 4) = γ by ring] at hs
    exact hs.symm
  have hz₀ : 0 ≤ z := (pow_nonneg hX 4).trans hz.1.le
  have hzpow : z ^ (γ / 4 - 1) ≤ 2 * X ^ (γ - 4) := by
    calc
      _ ≤ (Y ^ (4 : ℕ)) ^ (γ / 4 - 1) :=
        Real.rpow_le_rpow hz₀ hz.2.le (sub_nonneg.mpr hp)
      _ = Y ^ (γ - 4) := by rw [hrpow_four hY, show 4 * (γ / 4 - 1) = γ - 4 by ring]
      _ ≤ (2 * X) ^ (γ - 4) := Real.rpow_le_rpow hY hYX (sub_nonneg.mpr hγ₄.le)
      _ ≤ 2 * X ^ (γ - 4) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX _)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (show γ - 4 ≤ 1 by linarith only [hγ₅]))
  have hderiv : γ / 4 * z ^ (γ / 4 - 1) ≤ 3 * X ^ (γ - 4) := by
    calc
      _ ≤ (3 / 2) * (2 * X ^ (γ - 4)) :=
        mul_le_mul (by linarith only [hγ₅]) hzpow (Real.rpow_nonneg hz₀ _) (by norm_num)
      _ = _ := by ring
  have hprod := mul_le_mul hderiv (show Y ^ 4 - X ^ 4 ≤ A by linarith only [hquartic])
    (sub_nonneg.mpr hlt.le) (show 0 ≤ 3 * X ^ (γ - 4) by positivity)
  rw [← hdiff] at hprod
  linarith only [hprod]

private theorem retention_four_large_le {γ X₀ Xt Y P Q K t s : ℝ}
    (hγ₄ : 4 < γ) (hγ₅ : γ < 5) (hXt : 1 ≤ Xt) (hXt₀ : Xt ≤ X₀)
    (hY : 0 ≤ Y) (hYX : Y ≤ 2 * Xt) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hquartic : Y ^ 4 ≤ Xt ^ 4 + 4 * P + 4 * Q + K * (1 + Xt ^ 2) * t ^ s)
    (hQ : |Q| ≤ K * Xt ^ 3 * t ^ (γ - 4)) :
    Y ^ γ ≤ Xt ^ γ + 12 * X₀ ^ (γ - 4) * |P| + (12 * K) * X₀ ^ (γ - 1) * t ^ (γ - 4)
      + (6 * K) * X₀ ^ (γ - 2) * t ^ s := by
  have hXt' : 0 ≤ Xt := zero_le_one.trans hXt
  have hX₀ := hXt'.trans hXt₀
  have hgap := sub_nonneg.mpr hγ₄.le
  let E := K * (1 + Xt ^ 2) * t ^ s
  have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
  have hA : 0 ≤ 4 * |P| + 4 * |Q| + E := by positivity
  change Y ^ 4 ≤ Xt ^ 4 + 4 * P + 4 * Q + E at hquartic
  have hinc := retention_four_increment_le hγ₄ hγ₅ hXt' hY hYX hA
    (by linarith only [hquartic, le_abs_self P, le_abs_self Q])
  have hweight := Real.rpow_le_rpow hXt' hXt₀ hgap
  have hweighted := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hweight (by norm_num : (0 : ℝ) ≤ 3)) hA
  have hQ' : |Q| ≤ K * X₀ ^ (3 : ℝ) * t ^ (γ - 4) := by
    rw [Real.rpow_ofNat]
    exact hQ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hXt' hXt₀ 3) hK) (Real.rpow_nonneg ht _))
  have hquad : 1 + Xt ^ 2 ≤ 2 * X₀ ^ 2 := by
    have hone : 1 ≤ Xt ^ 2 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hXt 2
    linarith only [hone, pow_le_pow_left₀ hXt' hXt₀ 2]
  have hE' : E ≤ (2 * K) * X₀ ^ (2 : ℝ) * t ^ s := by
    calc
      _ ≤ K * (2 * X₀ ^ 2) * t ^ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad hK) (Real.rpow_nonneg ht _)
      _ = _ := by rw [Real.rpow_ofNat]; ring
  have hQterm : 12 * X₀ ^ (γ - 4) * |Q| ≤ (12 * K) * X₀ ^ (γ - 1) * t ^ (γ - 4) := by
    calc
      _ ≤ (12 * X₀ ^ (γ - 4)) * (K * X₀ ^ (3 : ℝ) * t ^ (γ - 4)) :=
        mul_le_mul_of_nonneg_left hQ' (by positivity)
      _ = (12 * K) * (X₀ ^ (γ - 4) * X₀ ^ (3 : ℝ)) * t ^ (γ - 4) := by ring
      _ = _ := by rw [← Real.rpow_add_of_nonneg hX₀ hgap (by norm_num),
        show γ - 4 + 3 = γ - 1 by ring]
  have hEterm : 3 * X₀ ^ (γ - 4) * E ≤ (6 * K) * X₀ ^ (γ - 2) * t ^ s := by
    calc
      _ ≤ (3 * X₀ ^ (γ - 4)) * ((2 * K) * X₀ ^ (2 : ℝ) * t ^ s) :=
        mul_le_mul_of_nonneg_left hE' (by positivity)
      _ = (6 * K) * (X₀ ^ (γ - 4) * X₀ ^ (2 : ℝ)) * t ^ s := by ring
      _ = _ := by rw [← Real.rpow_add_of_nonneg hX₀ hgap (by norm_num),
        show γ - 4 + 2 = γ - 2 by ring]
  linarith only [hinc, hweighted, hQterm, hEterm]

private theorem retention_four_absorb_power {m d s κ B c t X : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d) (hB : 0 ≤ B) (hc : 0 < c)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hX : 0 ≤ X)
    (hexp : -1 + κ ≤ s + (s - 1) * (m / d)) :
    B * X ^ m * t ^ s ≤ c / 8 * X ^ (m + d) * t
      + (B * (8 * B / c) ^ (m / d)) * t ^ (-1 + κ) := by
  let A := 8 * B / c
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  by_cases hlarge : A * t ^ (s - 1) ≤ X ^ d
  · have htime : t ^ (s - 1) * t = t ^ s := by
      rw [Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
    calc
      _ = c / 8 * X ^ m * (A * t ^ (s - 1)) * t := by
        rw [mul_assoc (c / 8 * X ^ m) (A * t ^ (s - 1)) t, mul_assoc A, htime]
        have hcoeff : c / 8 * A = B := by dsimp only [A]; field_simp
        calc
          B * X ^ m * t ^ s = (c / 8 * A) * X ^ m * t ^ s := by rw [hcoeff]
          _ = _ := by ring
      _ ≤ c / 8 * X ^ m * X ^ d * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlarge (by positivity)) ht.le
      _ = c / 8 * X ^ (m + d) * t := by
        rw [Real.rpow_add_of_nonneg hX hm hd.le, mul_assoc (c / 8)]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hXpow : X ^ m ≤ (A * t ^ (s - 1)) ^ (m / d) := by
      calc
        _ = (X ^ d) ^ (m / d) := by
          rw [← Real.rpow_mul hX, show d * (m / d) = m by field_simp]
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hX _) (le_of_not_ge hlarge) (by positivity)
    calc
      _ ≤ B * (A * t ^ (s - 1)) ^ (m / d) * t ^ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXpow hB) (Real.rpow_nonneg ht.le _)
      _ = (B * A ^ (m / d)) * t ^ (s + (s - 1) * (m / d)) := by
        rw [Real.mul_rpow hA (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
          ← mul_assoc B, Real.rpow_add ht, mul_assoc (B * A ^ (m / d)), mul_comm (t ^ s)]
      _ ≤ (B * A ^ (m / d)) * t ^ (-1 + κ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht ht₁ hexp) (by positivity)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Internal real-number step used in the proof of `le:iteration_deterministic_bounds_mid2`
(L7413–7478). -/
theorem retention_four_core {γ₁ κ a c K : ℝ} (hγ₄ : 4 < γ₁) (hγ₅ : γ₁ < 5) (hκ : 0 ≤ κ)
    (ha : 0 ≤ a) (hc : 0 < c) (hK : 1 ≤ K)
    (hA : γ₁ / 5 + κ ≤ 1) (hB : γ₁ * (κ / 2 + 2 * a) + κ ≤ 1) (hC : 5 * (κ / 2 + 2 * a) ≤ 1)
    (hD : (2 * κ + 8 * a) * (γ₁ + 2) / 4 + κ ≤ (6 - γ₁) / 4)
    (hE : κ ≤ (γ₁ - 4) * (γ₁ + 1) / 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t X₀ Xt Y R P Q : ℝ, 0 < t → t ≤ 1 → 0 ≤ Xt → Xt ≤ X₀ →
      0 ≤ Y → 0 ≤ R → Y ≤ Xt + R → R ≤ K * t ^ (-(κ / 2 + 2 * a)) →
      Y ^ 4 ≤ Xt ^ 4 + 4 * P + 4 * Q + K * (1 + Xt ^ 2) * t ^ (-(8 * a + 2 * κ)) →
      |P| ≤ K * Xt ^ 3 * t ^ (-(κ / 2 + 2 * a)) →
      |Q| ≤ K * Xt ^ 3 * t ^ (γ₁ - 4) →
      (1 ≤ Xt → c * X₀ ^ (γ₁ + 2) * t ≤ X₀ ^ γ₁ - Xt ^ γ₁) →
      Y ^ γ₁ ≤ X₀ ^ γ₁ - 3 / 4 * (X₀ ^ γ₁ - Xt ^ γ₁) + C * t ^ (-1 + κ)
        + C * X₀ ^ (γ₁ - 4) * |P| := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hγ₀ : 0 < γ₁ := by linarith only [hγ₄]
  let s := -(8 * a + 2 * κ)
  let BQ := 12 * K
  let BE := 6 * K
  let Csmall := (2 * K) ^ γ₁
  let CQ := BQ * (8 * BQ / c) ^ ((γ₁ - 1) / (3 : ℝ))
  let CE := BE * (8 * BE / c) ^ ((γ₁ - 2) / (4 : ℝ))
  let C := Csmall + 12 + (CQ + CE)
  have hCQ : 0 ≤ CQ := by dsimp only [CQ, BQ]; positivity
  have hCE : 0 ≤ CE := by dsimp only [CE, BE]; positivity
  have hCsmall : 0 ≤ Csmall := by dsimp only [Csmall]; positivity
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC₀, ?_⟩
  intro t X₀ Xt Y R P Q ht ht₁ hXt hXt₀ hY _ hsum hrough hquartic _ hQ hdecrease
  have hX₀ := hXt.trans hXt₀
  have htime := Real.rpow_nonneg ht.le (-1 + κ)
  by_cases hsmall : Xt ≤ K * t ^ (-1 / 5 : ℝ)
  · have hsmall_pow := retention_four_le_of_le_envelope hγ₀ ht ht₁ hA hB hK₀ hY hsum hsmall hrough
    have htime_bound := mul_le_mul_of_nonneg_right
      (show Csmall ≤ C by dsimp only [C]; linarith only [hCQ, hCE]) htime
    have hbase : 0 ≤ X₀ ^ γ₁ - 3 / 4 * (X₀ ^ γ₁ - Xt ^ γ₁) := by
      linarith only [Real.rpow_nonneg hX₀ γ₁, Real.rpow_nonneg hXt γ₁]
    have hPterm : 0 ≤ C * X₀ ^ (γ₁ - 4) * |P| := by positivity
    linarith only [hsmall_pow, htime_bound, hbase, hPterm]
  · let e := κ / 2 + 2 * a
    have he : 0 ≤ e := by dsimp only [e]; positivity
    have hlarge : K * t ^ (-e) ≤ Xt := calc
      _ ≤ K * t ^ (-1 / 5 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by dsimp only [e]; linarith only [hC])) hK₀
      _ ≤ Xt := le_of_not_ge hsmall
    have hXt₁ : 1 ≤ Xt := calc
      1 ≤ K := hK
      _ ≤ K * t ^ (-e) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht₁ (neg_nonpos.mpr he)) hK₀
      _ ≤ Xt := hlarge
    have hYX : Y ≤ 2 * Xt := by linarith only [hsum, hrough.trans hlarge]
    change Y ^ 4 ≤ Xt ^ 4 + 4 * P + 4 * Q + K * (1 + Xt ^ 2) * t ^ s at hquartic
    have hincrement := retention_four_large_le hγ₄ hγ₅ hXt₁ hXt₀ hY hYX hK₀ ht.le hquartic hQ
    have hQexp : -1 + κ ≤ (γ₁ - 4) + (γ₁ - 4 - 1) * ((γ₁ - 1) / 3) := by
      calc
        _ ≤ -1 + (γ₁ - 4) * (γ₁ + 1) / 3 := by linarith only [hE]
        _ = _ := by ring
    have hEexp : -1 + κ ≤ s + (s - 1) * ((γ₁ - 2) / 4) := by
      calc
        _ ≤ -1 + ((6 - γ₁) / 4 - (2 * κ + 8 * a) * (γ₁ + 2) / 4) := by linarith only [hD]
        _ = _ := by dsimp only [s]; ring
    have hQabsorb := retention_four_absorb_power (by linarith only [hγ₄] : 0 ≤ γ₁ - 1)
      (by norm_num : (0 : ℝ) < 3) (show 0 ≤ BQ by dsimp only [BQ]; positivity) hc ht ht₁ hX₀ hQexp
    have hEabsorb := retention_four_absorb_power (by linarith only [hγ₄] : 0 ≤ γ₁ - 2)
      (by norm_num : (0 : ℝ) < 4) (show 0 ≤ BE by dsimp only [BE]; positivity) hc ht ht₁ hX₀ hEexp
    rw [show γ₁ - 1 + 3 = γ₁ + 2 by ring] at hQabsorb
    rw [show γ₁ - 2 + 4 = γ₁ + 2 by ring] at hEabsorb
    have htime_bound := mul_le_mul_of_nonneg_right
      (show CQ + CE ≤ C by dsimp only [C]; linarith only [hCsmall]) htime
    have hPbound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show 12 ≤ C by dsimp only [C]; linarith only [hCsmall, hCQ, hCE])
        (Real.rpow_nonneg hX₀ (γ₁ - 4))) (abs_nonneg P)
    linarith only [hincrement, hQabsorb, hEabsorb, hdecrease hXt₁, htime_bound, hPbound]

/-- Internal real-number core of the coefficient arithmetic that keeps `½ Dec_t` in
`pr:iteration_detarministic_bounds` (`e:iteration_deterministic_bounds`, L7239–7266, with
`e:dec_defn` L7268–7272; the source suppresses it at L7312–7313). The energy is
`‖F‖² + ‖h‖_4^{γ₁} + ‖h‖_r^{γ₂} + 10` (`main:eq-covariant-energy`, L1965–1968).
Variables, at a fixed `t ∈ (0, T]`:
* `s = t^{-1+κ}`;
* `F₀ = ‖F_{B⁺}(0)‖²`, `Ft = ‖F_{B⁺}(t)‖²`, `Fs = ‖F_{B+S}(t)‖²`,
  `Dc = 2‖∇*_{B⁺} F_{B⁺}‖²_{L²_{t,x}}`, `Dg = ‖∇_{B⁺} F_{B⁺}‖²_{L²_{t,x}}` (`Dg ≤ Dc` is the 2D
  remark after `e:Dec_lower_bound`, L7286; cf. `norm_covDivCurvature_sq`), `Ft ≤ F₀ - Dc` from
  `prop:monotonicity` (cf. `IsYMFlowOn.curvature_energy_identity`);
* `M = t^{-1-10a}(‖𝔅‖²_{L¹_t L²_x} + ‖t^{1/2} 𝔅‖²_{L²_{t,x}})` with `𝔅 = 𝔅(H ⊗ ∇_{B+S} H)`,
  the left side of `mid4`, which enters `mid1` with `mid1`'s constant `C₁`; `R` = the rough
  terms `e:iteration_deterministic_bounds2`–`4`;
* `A₀ = ‖h₀⁺‖_4^{γ₁}`, `At = ‖h⁺(t)‖_4^{γ₁}`, `Y = ‖H(t)‖_4^{γ₁}`,
  `P = ‖h₀⁺‖_4^{γ₁-4}|∫ |h⁺|²⟨h⁺, h_lin⟩|` (`mid2`'s last term, bounded by `mid5`),
  `P₀` = the linearised pairing `e:iteration_deterministic_bounds5`;
* `B₀ = ‖h₀⁺‖_r^{γ₂}`, `Bt = ‖h⁺(t)‖_r^{γ₂}`, `Z = ‖H(t)‖_r^{γ₂}`;
* `D₄`, `Dᵣ` = the two thresholded entries of `Dec_t`, bounded by the drops via
  `pr:shiggsdet_decrease`.
Order of constants: `C₁` (from `mid1`, which also multiplies `M`) and `C₂` (from `mid2`) are
fixed first; `ε` depends only on `C₁, C₂`; `mid4` and `mid5` are then applied with that `ε`,
giving `C₄ = C_ε`, `C₅ = C_ε`; `C₃` (from `mid3`) is independent of `ε`. The conclusion has a
single constant `C`, as in the source. -/
theorem iteration_energy_assembly_core {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C₃ C₄ C₅ : ℝ, 0 ≤ C₃ → 0 ≤ C₄ → 0 ≤ C₅ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ s F₀ Ft Fs Dc Dg M R A₀ At Y P P₀ B₀ Bt Z D₄ Dᵣ : ℝ, 0 ≤ s → 0 ≤ P₀ →
          Ft ≤ F₀ - Dc → 0 ≤ Dc → Dg ≤ Dc →
          Fs - Ft ≤ Dg / 10 + C₁ * s + C₁ * M + R →
          M ≤ ε * (A₀ - At) + C₄ * s →
          Y ≤ A₀ - 3 / 4 * (A₀ - At) + C₂ * s + C₂ * P →
          P ≤ ε * (A₀ - At) + C₅ * s + P₀ →
          Z ≤ B₀ - 3 / 4 * (B₀ - Bt) + C₃ * s →
          0 ≤ A₀ - At → D₄ ≤ A₀ - At → 0 ≤ B₀ - Bt → Dᵣ ≤ B₀ - Bt →
          Fs + Y + Z + 10 ≤
            (F₀ + A₀ + B₀ + 10) - 1 / 2 * (Dc + Dᵣ + D₄) + C * s + R + C * P₀ := by
  let ε : ℝ := 1 / (4 * (1 + C₁ + C₂))
  have hsum : 0 < 1 + C₁ + C₂ := by positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεcoeff : ε * (1 + C₁ + C₂) = 1 / 4 := by
    dsimp only [ε]
    field_simp [hsum.ne']
  refine ⟨ε, hε, ?_⟩
  intro C₃ C₄ C₅ hC₃ hC₄ hC₅
  let C := C₁ + C₁ * C₄ + C₂ + C₂ * C₅ + C₃
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₂C : C₂ ≤ C := by
    dsimp only [C]
    linarith only [hC₁, hC₃, mul_nonneg hC₁ hC₄, mul_nonneg hC₂ hC₅]
  refine ⟨C, hC, ?_⟩
  intro s F₀ Ft Fs Dc Dg M R A₀ At Y P P₀ B₀ Bt Z D₄ Dᵣ
    _ hP₀ hFt hDc hDg hFs hM hY hP hZ hA hD₄ hB hDᵣ
  have hMweighted := mul_le_mul_of_nonneg_left hM hC₁
  have hPweighted := mul_le_mul_of_nonneg_left hP hC₂
  have hP₀weighted := mul_le_mul_of_nonneg_right hC₂C hP₀
  have habsorb : C₁ * (ε * (A₀ - At)) + C₂ * (ε * (A₀ - At)) ≤ 1 / 4 * (A₀ - At) := by
    calc
      _ ≤ ε * (A₀ - At) + C₁ * (ε * (A₀ - At)) + C₂ * (ε * (A₀ - At)) := by
        linarith only [mul_nonneg hε.le hA]
      _ = (ε * (1 + C₁ + C₂)) * (A₀ - At) := by ring
      _ = _ := by rw [hεcoeff]
  have htime : C * s = C₁ * s + C₁ * (C₄ * s) + C₂ * s + C₂ * (C₅ * s) + C₃ * s := by
    dsimp only [C]
    ring
  linarith only [hFt, hDc, hDg, hFs, hMweighted, hY, hPweighted, hZ, hD₄, hB, hDᵣ,
    hP₀weighted, habsorb, htime]

/-- Internal (L7358–7410): the Young-inequality assembly of `le:F_BS_expansion` at a fixed
`t ∈ (0, 1]`. `X = ‖∇_{B⁺} F_{B⁺}‖_{L²([0,t]×𝕋²)}`, `J` the current norm of L7376;
`E₁` is the error of the curvature-energy comparison (L7362), `E₂` the smooth-curvature
pairing (L7382–7383), `E₃` the rough-curvature pairing (L7387), `E₄` the bracket pairing
(L7400), `E₅` the last term (L7408). The exponents are those of the source with `a = 𝔞`. -/
theorem mid1_young_core {a κ K : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκa : κ ≤ a)
    (h20 : 20 * a + 3 * κ ≤ 1) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t X J E₁ E₂ E₃ E₄ E₅ : ℝ, 0 < t → t ≤ 1 → 0 ≤ X → 0 ≤ J →
      E₁ ≤ K * (t ^ (-10 * a - κ) * X + t ^ (-1 + κ)) →
      E₂ ≤ K * (t ^ (-(1 / 2) - 21 / 10 * a) * X * J
        + t ^ (-1 - 32 / 10 * a - κ / 2) * J) →
      E₃ ≤ K * (t ^ (-1 - 31 / 10 * a - κ / 2) + t ^ (-(1 / 2) - 51 / 10 * a - κ)) * J →
      E₄ ≤ K * t ^ (-1 - 23 / 10 * a) * J ^ 2 →
      E₅ ≤ K * t ^ (-1 - 8 * a) * J ^ 2 →
      E₁ + 2 * E₂ + 2 * E₃ + 2 * E₄ + E₅ ≤
        X ^ 2 / 10 + C * t ^ (-1 + κ) + C * t ^ (-1 - 10 * a) * J ^ 2 := by
  let timeCoeff := 5 * K ^ 2 + K + 3
  let currentCoeff := 32 * K ^ 2 + 3 * K
  have htimeCoeff : 0 ≤ timeCoeff := by dsimp only [timeCoeff]; positivity
  have hcurrentCoeff : 0 ≤ currentCoeff := by dsimp only [currentCoeff]; positivity
  refine ⟨timeCoeff + currentCoeff, add_nonneg htimeCoeff hcurrentCoeff, ?_⟩
  intro t X J E₁ E₂ E₃ E₄ E₅ ht ht₁ _ _ hE₁ hE₂ hE₃ hE₄ hE₅
  let b := -1 + κ
  let d := -1 - 10 * a
  have hpow {u v : ℝ} (h : u ≤ v) : t ^ v ≤ t ^ u :=
    Real.rpow_le_rpow_of_exponent_ge ht ht₁ h
  have hsq (s : ℝ) : (t ^ s) ^ 2 = t ^ (2 * s) := by
    rw [pow_two, ← Real.rpow_add ht, two_mul]
  have hyoung (u : ℝ) : u * X ≤ X ^ 2 / 20 + 5 * u ^ 2 := by
    nlinarith only [sq_nonneg (X - 10 * u)]
  have hlinear (s : ℝ) (hs : d ≤ 2 * s - b) :
      2 * K * t ^ s * J ≤ t ^ b + 4 * K ^ 2 * t ^ d * J ^ 2 := by
    have hproduct : t ^ (b / 2) * t ^ (s - b / 2) = t ^ s := by
      rw [← Real.rpow_add ht, show b / 2 + (s - b / 2) = s by ring]
    have htimeSq : (t ^ (b / 2)) ^ 2 = t ^ b := by
      rw [hsq, show 2 * (b / 2) = b by ring]
    have hcurrentSq : (t ^ (s - b / 2)) ^ 2 ≤ t ^ d := by
      rw [hsq]
      exact hpow (by linarith only [hs])
    calc
      _ = t ^ (b / 2) * (2 * K * t ^ (s - b / 2) * J) := by
        rw [← hproduct]
        ring
      _ ≤ (t ^ (b / 2)) ^ 2 + (2 * K * t ^ (s - b / 2) * J) ^ 2 := by
        nlinarith only [sq_nonneg (t ^ (b / 2) - (2 * K * t ^ (s - b / 2) * J) / 2),
          sq_nonneg (2 * K * t ^ (s - b / 2) * J)]
      _ = t ^ b + (4 * K ^ 2 * J ^ 2) * (t ^ (s - b / 2)) ^ 2 := by
        rw [htimeSq]
        ring
      _ ≤ t ^ b + (4 * K ^ 2 * J ^ 2) * t ^ d :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcurrentSq (by positivity))
      _ = _ := by ring
  have hfirst : K * t ^ (-10 * a - κ) * X ≤ X ^ 2 / 20 + 5 * K ^ 2 * t ^ b := by
    have htime : (t ^ (-10 * a - κ)) ^ 2 ≤ t ^ b := by
      rw [hsq]
      exact hpow (by dsimp only [b]; linarith only [h20])
    calc
      _ ≤ X ^ 2 / 20 + 5 * (K * t ^ (-10 * a - κ)) ^ 2 := hyoung _
      _ = X ^ 2 / 20 + (5 * K ^ 2) * (t ^ (-10 * a - κ)) ^ 2 := by ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left htime (by positivity))
  have hsecond : 2 * K * t ^ (-(1 / 2) - 21 / 10 * a) * X * J ≤
      X ^ 2 / 20 + 20 * K ^ 2 * t ^ d * J ^ 2 := by
    have htime : (t ^ (-(1 / 2) - 21 / 10 * a)) ^ 2 ≤ t ^ d := by
      rw [hsq]
      exact hpow (by dsimp only [d]; linarith only [hκ, hκa])
    calc
      _ = (2 * K * t ^ (-(1 / 2) - 21 / 10 * a) * J) * X := by ring
      _ ≤ X ^ 2 / 20 + 5 * (2 * K * t ^ (-(1 / 2) - 21 / 10 * a) * J) ^ 2 := hyoung _
      _ = X ^ 2 / 20 + (20 * K ^ 2 * J ^ 2) * (t ^ (-(1 / 2) - 21 / 10 * a)) ^ 2 := by ring
      _ ≤ X ^ 2 / 20 + (20 * K ^ 2 * J ^ 2) * t ^ d :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left htime (by positivity))
      _ = _ := by ring
  have hlinear₂ := hlinear (-1 - 32 / 10 * a - κ / 2)
    (by dsimp only [b, d]; linarith only [ha, hκa])
  have hlinear₃ := hlinear (-1 - 31 / 10 * a - κ / 2)
    (by dsimp only [b, d]; linarith only [ha, hκa])
  have hlinear₄ := hlinear (-(1 / 2) - 51 / 10 * a - κ)
    (by dsimp only [b, d]; linarith only [ha, h20])
  have hfourth : 2 * E₄ ≤ 2 * K * t ^ d * J ^ 2 := calc
    _ ≤ 2 * (K * t ^ (-1 - 23 / 10 * a) * J ^ 2) := by linarith only [hE₄]
    _ = (2 * K * J ^ 2) * t ^ (-1 - 23 / 10 * a) := by ring
    _ ≤ (2 * K * J ^ 2) * t ^ d := mul_le_mul_of_nonneg_left
      (hpow (by dsimp only [d]; linarith only [ha])) (by positivity)
    _ = _ := by ring
  have hfifth : E₅ ≤ K * t ^ d * J ^ 2 := calc
    _ ≤ K * t ^ (-1 - 8 * a) * J ^ 2 := hE₅
    _ = (K * J ^ 2) * t ^ (-1 - 8 * a) := by ring
    _ ≤ (K * J ^ 2) * t ^ d := mul_le_mul_of_nonneg_left
      (hpow (by dsimp only [d]; linarith only [ha])) (by positivity)
    _ = _ := by ring
  change E₁ ≤ K * (t ^ (-10 * a - κ) * X + t ^ b) at hE₁
  change _ ≤ X ^ 2 / 10 + (timeCoeff + currentCoeff) * t ^ b
    + (timeCoeff + currentCoeff) * t ^ d * J ^ 2
  calc
    _ ≤ X ^ 2 / 10 + timeCoeff * t ^ b + currentCoeff * t ^ d * J ^ 2 := by
      dsimp only [timeCoeff, currentCoeff]
      linarith only [hE₁, hE₂, hE₃, hfirst, hsecond, hlinear₂, hlinear₃, hlinear₄,
        hfourth, hfifth]
    _ ≤ _ := add_le_add
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hcurrentCoeff) (Real.rpow_nonneg ht.le _)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left htimeCoeff) (Real.rpow_nonneg ht.le _)) (sq_nonneg J))

omit [FiniteDimensional ℝ V] in
/-- Internal (L7436, first display of the proof of `le:iteration_deterministic_bounds_mid2`):
the pointwise quartic expansion `|h + ρ|⁴ ≤ |h|⁴ + 4|h|²⟨h, ρ⟩ + 8|h|²|ρ|² + 3|ρ|⁴`. -/
theorem norm_add_pow_four_le (h ρ : V) :
    ‖h + ρ‖ ^ 4 ≤ ‖h‖ ^ 4 + 4 * ‖h‖ ^ 2 * inner ℝ h ρ + 8 * ‖h‖ ^ 2 * ‖ρ‖ ^ 2
      + 3 * ‖ρ‖ ^ 4 := by
  have hinnerSq : (inner ℝ h ρ) ^ 2 ≤ ‖h‖ ^ 2 * ‖ρ‖ ^ 2 := calc
    _ = |inner ℝ h ρ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖h‖ * ‖ρ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm h ρ) _
    _ = _ := mul_pow _ _ _
  calc
    _ = (‖h + ρ‖ ^ 2) ^ 2 := by ring
    _ = (‖h‖ ^ 2 + 2 * inner ℝ h ρ + ‖ρ‖ ^ 2) ^ 2 := by rw [norm_add_sq_real]
    _ ≤ _ := by nlinarith only [hinnerSq, sq_nonneg (inner ℝ h ρ - ‖ρ‖ ^ 2)]

omit [FiniteDimensional ℝ V] in
/-- Internal (L7436): the integrated quartic expansion in the form consumed by
`retention_four_core` (hypothesis `Y⁴ ≤ Xt⁴ + 4P + 4Q + K(1 + Xt²) t^{−(8a+2κ)}`), with
`ρ = ρ_lin + ρ_rem`, `|ρ| ≤ R` and the torus volume `(2π)²` (`torus_volume_univ`). -/
theorem integral_norm_add_pow_four_le {h ρl ρr : Torus2 → V} (hh : Continuous h)
    (hl : Continuous ρl) (hr : Continuous ρr) {R : ℝ} (hR : ∀ x, ‖ρl x + ρr x‖ ≤ R) :
    (∫ x, ‖h x + (ρl x + ρr x)‖ ^ 4) ≤
      (∫ x, ‖h x‖ ^ 4) + 4 * (∫ x, ‖h x‖ ^ 2 * inner ℝ (h x) (ρl x))
        + 4 * (∫ x, ‖h x‖ ^ 2 * inner ℝ (h x) (ρr x))
        + 8 * R ^ 2 * (2 * Real.pi) * Real.sqrt (∫ x, ‖h x‖ ^ 4)
        + 3 * R ^ 4 * (2 * Real.pi) ^ 2 := by
  have hintegrable {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbase : Integrable (fun x => ‖h x‖ ^ 4) volume := hintegrable (hh.norm.pow 4)
  have hcross {f : Torus2 → V} (hf : Continuous f) :
      Integrable (fun x => 4 * (‖h x‖ ^ 2 * inner ℝ (h x) (f x))) volume :=
    hintegrable (continuous_const.mul ((hh.norm.pow 2).mul (hh.inner hf)))
  have hquadratic : Integrable (fun x => (8 * R ^ 2) * ‖h x‖ ^ 2) volume :=
    hintegrable (continuous_const.mul (hh.norm.pow 2))
  have hremainder : Integrable (fun _ : Torus2 => 3 * R ^ 4) volume := integrable_const _
  have hl₂ : (∫ x, ‖h x‖ ^ 2) ≤ (2 * Real.pi) * Real.sqrt (∫ x, ‖h x‖ ^ 4) := by
    have hholder := torus_integral_rpow_rpow_le (hh.norm.pow 2) (fun x => sq_nonneg ‖h x‖)
      (p := 1) (q := 2) zero_lt_one (by norm_num)
    simpa only [div_one, Real.rpow_one, Real.rpow_two, Pi.pow_apply, ← pow_mul, Nat.reduceMul,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi)] using hholder
  calc
    _ ≤ ∫ x, ‖h x‖ ^ 4 + 4 * (‖h x‖ ^ 2 * inner ℝ (h x) (ρl x))
          + 4 * (‖h x‖ ^ 2 * inner ℝ (h x) (ρr x)) + (8 * R ^ 2) * ‖h x‖ ^ 2 + 3 * R ^ 4 := by
      refine integral_mono (hintegrable ((hh.add (hl.add hr)).norm.pow 4))
        ((((hbase.add (hcross hl)).add (hcross hr)).add hquadratic).add hremainder) ?_
      intro x
      have hquartic := norm_add_pow_four_le (h x) (ρl x + ρr x)
      rw [inner_add_right] at hquartic
      have hsq := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hR x) 2) (show 0 ≤ 8 * ‖h x‖ ^ 2 by positivity)
      have hfour := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hR x) 4) (show (0 : ℝ) ≤ 3 by norm_num)
      dsimp only
      linarith only [hquartic, hsq, hfour]
    _ = (∫ x, ‖h x‖ ^ 4) + 4 * (∫ x, ‖h x‖ ^ 2 * inner ℝ (h x) (ρl x))
        + 4 * (∫ x, ‖h x‖ ^ 2 * inner ℝ (h x) (ρr x))
        + (8 * R ^ 2) * (∫ x, ‖h x‖ ^ 2) + 3 * R ^ 4 * (2 * Real.pi) ^ 2 := by
      have hsum₁ := integral_add hbase (hcross hl)
      have hsum₂ := integral_add (hbase.add (hcross hl)) (hcross hr)
      have hsum₃ := integral_add ((hbase.add (hcross hl)).add (hcross hr)) hquadratic
      have hsum₄ := integral_add (((hbase.add (hcross hl)).add (hcross hr)).add hquadratic)
        hremainder
      simp only [Pi.add_apply] at hsum₁ hsum₂ hsum₃ hsum₄
      rw [hsum₄, hsum₃, hsum₂, hsum₁,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
        measureReal_def, torus_volume_univ, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
    _ ≤ _ := by
      have hweighted := mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ 8 * R ^ 2 by positivity)
      linarith only [hweighted]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Internal (L7490–7503, first steps of `le:iteration_deterministic_bounds_mid3`): Minkowski on
the torus in the form consumed by `retention_cube_core` (`H ≤ Xt + R'`), for `1 ≤ p` and
`|ρ| ≤ R`. -/
theorem integral_rpow_add_le {p : ℝ} (hp : 1 ≤ p) {h ρ : Torus2 → V} (hh : Continuous h)
    (hρ : Continuous ρ) {R : ℝ} (hR : ∀ x, ‖ρ x‖ ≤ R) :
    (∫ x, ‖h x + ρ x‖ ^ p) ^ (1 / p) ≤
      (∫ x, ‖h x‖ ^ p) ^ (1 / p) + R * ((2 * Real.pi) ^ 2) ^ (1 / p) := by
  let q := ENNReal.ofReal p
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hq₀ : q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp₀
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq₁ : 1 ≤ q := by
    simpa only [q, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hqReal : q.toReal = p := ENNReal.toReal_ofReal hp₀.le
  have hnorm {f : Torus2 → V} (hf : Continuous f) :
      lpNorm f q volume = (∫ x, ‖f x‖ ^ p) ^ (1 / p) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hq₀ hqtop hf.aestronglyMeasurable, hqReal, one_div]
  have hR₀ : 0 ≤ R := (norm_nonneg (ρ 0)).trans (hR 0)
  have hconst : MemLp (fun _ : Torus2 => R) q volume := memLp_const R
  have hbound := lpNorm_mono_real hconst hR
  rw [lpNorm_const' hq₀ hqtop, hqReal, measureReal_def, torus_volume_univ,
    ENNReal.toReal_ofReal (by positivity), Real.norm_of_nonneg hR₀, ← one_div] at hbound
  have hhLp : MemLp h q volume := hh.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hsum : Continuous (h + ρ) := hh.add hρ
  have htriangle := lpNorm_add_le (g := ρ) hhLp hq₁
  rw [hnorm hsum, hnorm hh] at htriangle
  simpa only [Pi.add_apply] using htriangle.trans (add_le_add (le_refl _) hbound)

/-- Internal (L7368): the adjoint action of a group element preserves the inner product on `𝔤`.
Polarization of `YMHSetting.norm_matrixAdjointOperator_apply` (or `YMHSetting.inner_Ad`). -/
theorem inner_matrixAdjointOperator (S : YMHSetting n 𝔤 V) (k : S.G) (X Y : 𝔤) :
    inner ℝ (S.matrixAdjointOperator k X) (S.matrixAdjointOperator k Y) = inner ℝ X Y := by
  exact S.inner_Ad k.1 k.2 X Y (S.matrixAdjointOperator k X) (S.matrixAdjointOperator k Y)
    (S.iota_matrixAdjointOperator k X) (S.iota_matrixAdjointOperator k Y)

/-- Internal (L7368–7370): the covariant curl of an adjoint-transformed one-form, taken with the
gauge-transformed connection, is the adjoint action on the original covariant curl. Two
applications of `YMHSetting.covD_matrixGaugeActionConn`. -/
theorem covariantCurl_matrixGaugeActionConn (S : YMHSetting n 𝔤 V) (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) (A : Torus2 → OneFormVal 𝔤) {C : Torus2 → OneFormVal 𝔤}
    (hC : Differentiable ℝ (C ∘ torusProj)) (x : Torus2) :
    covariantCurl S (S.matrixGaugeActionConn g A)
        (fun y => WithLp.toLp 2 fun j => S.matrixAdjointOperator (g y) (C y j)) x =
      S.matrixAdjointOperator (g x) (covariantCurl S A C x) := by
  have hComp (j : Fin 2) : Differentiable ℝ ((fun y => C y j) ∘ torusProj) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp hC
  unfold covariantCurl
  change covD S.bracket (S.matrixGaugeActionConn g A) 0
      (fun y => S.matrixAdjointOperator (g y) (C y 1)) x -
    covD S.bracket (S.matrixGaugeActionConn g A) 1
      (fun y => S.matrixAdjointOperator (g y) (C y 0)) x = _
  rw [S.covD_matrixGaugeActionConn g hg A (hComp 1) 0 x,
    S.covD_matrixGaugeActionConn g hg A (hComp 0) 1 x, map_sub]

/-- Internal (L7366–7373, `e:iteration_deterministic_bounds_mid1_mid1` and `…_mid2`): with the
rough flow written as `g • (B⁺ + u)` (as in
`YMHSetting.exists_rough_yangMills_on_admissible_horizon`,
where `B_g t = g t • (B t + u t)`) and the connection correction written as `Ad_g C`
(`C = Ad_{g⁻¹} S`), the curvature–curl pairing splits into the smooth-curvature pairing and the
rough-curvature pairing. Combine `YMHSetting.curvature_matrixGaugeActionConn`,
`covariantCurl_matrixGaugeActionConn`, `inner_matrixAdjointOperator` and
`curvature_zero_one_add_covariantCurl`. -/
theorem inner_curvature_covariantCurl_gauge_split (S : YMHSetting n 𝔤 V) (g : Torus2 → S.G)
    (hg : IsSmoothGauge S g) {Bp u C : Torus2 → OneFormVal 𝔤}
    (hBp : ContDiff ℝ 1 (Bp ∘ torusProj)) (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) (x : Torus2) :
    inner ℝ (curvature S (S.matrixGaugeActionConn g (Bp + u)) x 0 1)
        (covariantCurl S (S.matrixGaugeActionConn g (Bp + u))
          (fun y => WithLp.toLp 2 fun j => S.matrixAdjointOperator (g y) (C y j)) x) =
      inner ℝ (curvature S Bp x 0 1) (covariantCurl S (Bp + u) C x)
        + inner ℝ (covariantCurl S Bp u x + S.bracket (u x 0) (u x 1))
            (covariantCurl S (Bp + u) C x) := by
  have hComponents {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
      (j : Fin 2) : Differentiable ℝ (fun y => A (torusProj y) j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).differentiable.comp
      (hA.differentiable (by simp))
  have hSum : Differentiable ℝ ((Bp + u) ∘ torusProj) :=
    (hBp.add hu).differentiable (by simp)
  rw [S.curvature_matrixGaugeActionConn g hg (Bp + u) hSum,
    covariantCurl_matrixGaugeActionConn S g hg (Bp + u) (hC.differentiable (by simp)),
    inner_matrixAdjointOperator,
    curvature_zero_one_add_covariantCurl S (hComponents hBp) (hComponents hu),
    add_assoc, inner_add_left]

private theorem torus_integral_mul_le_sqrt_mul_sqrt {f g : Torus2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf₀ : ∀ y, 0 ≤ f y) (hg₀ : ∀ y, 0 ≤ g y) :
    (∫ y, f y * g y) ≤ Real.sqrt (∫ y, f y ^ 2) * Real.sqrt (∫ y, g y ^ 2) := by
  have hmem {p : Torus2 → ℝ} (hp : Continuous p) : MemLp p (ENNReal.ofReal 2) volume :=
    hp.memLp_of_hasCompactSupport (.of_compactSpace _)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall hg₀) (hmem hf) (hmem hg)

open Set in
/-- Internal (L7378–7384, first bound after `e:iteration_deterministic_bounds_mid1_mid2`):
the pairing of the smooth curvature with the curl of `C` along `B⁺ + u`, after integration by
parts (`integral_inner_curvature_covariantCurl_eq`), is bounded by `‖C‖_{L²}` times the smooth
curvature-gradient loss of `le:DF_bound` (`sqrt_time_mul_curvatureGradient_energy_le_curvNorm`)
plus `‖F_{B⁺}‖_{L²} ‖u‖_∞ ‖C‖_{L²}`. The `L²` analogue of
`abs_integral_inner_curvature_covariantCurl_le_smooth_gradient`. -/
theorem abs_integral_inner_curvature_covariantCurl_add_le_L2 (S : YMHSetting n 𝔤 V) {t : ℝ}
    (ht : 0 < t) {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 t) Bp)
    {u C : Torus2 → OneFormVal 𝔤} (hu : ContDiff ℝ 1 (u ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {a : ℝ} (ha : 0 ≤ a) (hSize : ∀ y, ‖u y‖ ≤ a) :
    let U (r : ℝ) := covariantGradient S.bracket (Bp r) (fun y => curvature S (Bp r) y 0 1)
    let E (r : ℝ) := ∫ y, ‖U r y‖ ^ 2
    |∫ y, inner ℝ (curvature S (Bp t) y 0 1) (covariantCurl S (Bp t + u) C y)| ≤
      Real.sqrt (∫ y, ‖C y‖ ^ 2) *
        ((1 + 2 * ‖S.bracket.toContinuousBilinearMap‖ *
            (curvNorm S Bp (fun r => curvature S (Bp r)) 0 t 0).toReal) *
            Real.sqrt (∫ r in 0..t, E r) / Real.sqrt t
          + 2 * ‖S.bracket.toContinuousBilinearMap‖ * a *
            Real.sqrt (∫ y, ‖curvature S (Bp t) y 0 1‖ ^ 2)) := by
  intro U E
  let F (y : Torus2) := curvature S (Bp t) y 0 1
  let D := covDivCurvature S (Bp t)
  let R (y : Torus2) := S.bracket (u y 0) (C y 1) - S.bracket (u y 1) (C y 0)
  let K := 2 * ‖S.bracket.toContinuousBilinearMap‖ * a
  let L := (1 + 2 * ‖S.bracket.toContinuousBilinearMap‖ *
      (curvNorm S Bp (fun r => curvature S (Bp r)) 0 t 0).toReal) *
      Real.sqrt (∫ r in 0..t, E r) / Real.sqrt t
  have hBs : ContDiff ℝ 2 (Bp t ∘ torusProj) :=
    (contDiff_torusLift_slice hB.1 (right_mem_Icc.mpr ht.le)).of_le (by simp)
  have hB₁ : ContDiff ℝ 1 (Bp t ∘ torusProj) := hBs.of_le (by simp)
  have hF : Continuous F := continuous_curvature_zero_one S hB₁
  have hD : Continuous D := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
    exact continuous_pi fun i => (continuous_finsetSum _ fun j _ =>
      continuous_covD_bracket S hB₁ (contDiff_curvature S (m := 1) hBs j i) j).neg
  have hCc := continuous_of_continuous_comp_torusProj hC.continuous
  have huc := continuous_of_continuous_comp_torusProj hu.continuous
  let proj (j : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j
  have hCovC (i j : Fin 2) : Continuous (covD S.bracket (Bp t) j (fun y => C y i)) :=
    continuous_covD_bracket S hB₁ ((proj i).contDiff.comp hC) j
  have hCurl : Continuous (covariantCurl S (Bp t) C) := (hCovC 1 0).sub (hCovC 0 1)
  have hBracket (i j : Fin 2) : Continuous (fun y => S.bracket (u y i) (C y j)) :=
    (S.bracket.toContinuousBilinearMap.continuous.comp ((proj i).continuous.comp huc)).clm_apply
      ((proj j).continuous.comp hCc)
  have hR : Continuous R := (hBracket 0 1).sub (hBracket 1 0)
  have hSplit (y : Torus2) :
      covariantCurl S (Bp t + u) C y = covariantCurl S (Bp t) C y + R y := by
    simp only [covariantCurl, covD, Pi.add_apply, PiLp.add_apply, map_add, LinearMap.add_apply, R]
    abel
  have hInt {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hPairing :
      (∫ y, inner ℝ (F y) (covariantCurl S (Bp t + u) C y)) =
        (∫ y, inner ℝ (D y) (C y)) + ∫ y, inner ℝ (F y) (R y) := by
    calc
      _ = ∫ y, inner ℝ (F y) (covariantCurl S (Bp t) C y) + inner ℝ (F y) (R y) := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [hSplit, inner_add_right]
      _ = _ := by
        rw [integral_add (hInt (hF.inner hCurl)) (hInt (hF.inner hR))]
        rw [integral_inner_curvature_covariantCurl_eq S hBs hC]
  have hSpatial : |∫ y, inner ℝ (D y) (C y)| ≤
      Real.sqrt (E t) * Real.sqrt (∫ y, ‖C y‖ ^ 2) := calc
    _ ≤ ∫ y, |inner ℝ (D y) (C y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, ‖D y‖ * ‖C y‖ := integral_mono (hInt (hD.inner hCc).abs)
      (hInt (hD.norm.mul hCc.norm)) (fun y => abs_real_inner_le_norm _ _)
    _ ≤ Real.sqrt (∫ y, ‖D y‖ ^ 2) * Real.sqrt (∫ y, ‖C y‖ ^ 2) :=
      torus_integral_mul_le_sqrt_mul_sqrt hD.norm hCc.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ = _ := by
      simp only [D, E, U, Proofs.norm_covDivCurvature_eq_norm_covariantGradient_curvature01]
  have hRbound (y : Torus2) : ‖R y‖ ≤ K * ‖C y‖ := by
    have hOp (i j : Fin 2) :
        ‖S.bracket (u y i) (C y j)‖ ≤ ‖S.bracket.toContinuousBilinearMap‖ * a * ‖C y‖ :=
      (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans (by
        gcongr
        · exact (PiLp.norm_apply_le (u y) i).trans (hSize y)
        · exact PiLp.norm_apply_le (C y) j)
    calc
      _ ≤ ‖S.bracket (u y 0) (C y 1)‖ + ‖S.bracket (u y 1) (C y 0)‖ := norm_sub_le _ _
      _ ≤ _ := by dsimp only [K]; linarith only [hOp 0 1, hOp 1 0]
  have hError : |∫ y, inner ℝ (F y) (R y)| ≤
      K * (Real.sqrt (∫ y, ‖F y‖ ^ 2) * Real.sqrt (∫ y, ‖C y‖ ^ 2)) := calc
    _ ≤ ∫ y, |inner ℝ (F y) (R y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, K * (‖F y‖ * ‖C y‖) := by
      refine integral_mono (hInt (hF.inner hR).abs) (hInt ((hF.norm.mul hCc.norm).const_mul _))
        (fun y => (abs_real_inner_le_norm _ _).trans ?_)
      rw [mul_left_comm K]
      exact mul_le_mul_of_nonneg_left (hRbound y) (norm_nonneg _)
    _ = K * (∫ y, ‖F y‖ * ‖C y‖) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (torus_integral_mul_le_sqrt_mul_sqrt hF.norm hCc.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) (by dsimp only [K]; positivity)
  have hGrad := sqrt_time_mul_curvatureGradient_energy_le_curvNorm S ht hB
  change Real.sqrt (t * E t) ≤ _ at hGrad
  rw [Real.sqrt_mul ht.le] at hGrad
  have hTime : Real.sqrt (E t) ≤ L :=
    (le_div_iff₀ (Real.sqrt_pos.2 ht)).2 ((mul_comm _ _).le.trans hGrad)
  change |∫ y, inner ℝ (F y) (covariantCurl S (Bp t + u) C y)| ≤
    Real.sqrt (∫ y, ‖C y‖ ^ 2) * (L + K * Real.sqrt (∫ y, ‖F y‖ ^ 2))
  rw [hPairing]
  calc
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hSpatial hError)
    _ ≤ L * Real.sqrt (∫ y, ‖C y‖ ^ 2) +
        K * (Real.sqrt (∫ y, ‖F y‖ ^ 2) * Real.sqrt (∫ y, ‖C y‖ ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_right hTime (Real.sqrt_nonneg _)) le_rfl
    _ = _ := by ring

/-- Internal (L7391–7401): the bracket pairing in the third term of `e:F_BS_expansion` is
bounded by the supremum of the curvature times `‖C‖²_{L²}`. -/
theorem abs_integral_inner_curvature_bracket_le (S : YMHSetting n 𝔤 V)
    {A C : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hC : Continuous C) {M : ℝ} (hM : ∀ y, ‖curvature S A y 0 1‖ ≤ M) :
    |∫ y, inner ℝ (curvature S A y 0 1) (S.bracket (C y 0) (C y 1))| ≤
      ‖S.bracket.toContinuousBilinearMap‖ * M * ∫ y, ‖C y‖ ^ 2 := by
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let Q (y : Torus2) := S.bracket (C y 0) (C y 1)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hComp (i : Fin 2) : Continuous (fun y => C y i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp hC
  have hQ : Continuous Q :=
    (S.bracket.toContinuousBilinearMap.continuous.comp (hComp 0)).clm_apply (hComp 1)
  have hInner : Continuous (fun y => inner ℝ (curvature S A y 0 1) (Q y)) :=
    (continuous_curvature_zero_one S hA).inner hQ
  have hBound (y : Torus2) : ‖Q y‖ ≤ β * ‖C y‖ * ‖C y‖ :=
    (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans (by
      gcongr
      · exact PiLp.norm_apply_le (C y) 0
      · exact PiLp.norm_apply_le (C y) 1)
  calc
    _ ≤ ∫ y, |inner ℝ (curvature S A y 0 1) (Q y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (β * M) * ‖C y‖ ^ 2 := by
      exact integral_mono (hInner.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
        (((hC.norm.pow 2).const_mul (β * M)).integrable_of_hasCompactSupport (.of_compactSpace _))
        (fun y => calc
          _ ≤ ‖curvature S A y 0 1‖ * ‖Q y‖ := abs_real_inner_le_norm _ _
          _ ≤ M * (β * ‖C y‖ * ‖C y‖) :=
            mul_le_mul (hM y) (hBound y) (norm_nonneg _) hM₀
          _ = (β * M) * ‖C y‖ ^ 2 := by ring)
    _ = _ := integral_const_mul _ _

/-- Internal (L7404–7409): the last term of `e:F_BS_expansion` is bounded by the covariant
gradient energy of `C` and `‖C‖²_∞ ‖C‖²_{L²}`. -/
theorem integral_norm_covariantCurl_add_bracket_sq_le (S : YMHSetting n 𝔤 V)
    {A C : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 1 (A ∘ torusProj))
    (hC : ContDiff ℝ 1 (C ∘ torusProj)) {M : ℝ} (hM : ∀ y, ‖C y‖ ≤ M) :
    (∫ y, ‖covariantCurl S A C y + S.bracket (C y 0) (C y 1)‖ ^ 2) ≤
      4 * (∫ y, ∑ i : Fin 2, ∑ j : Fin 2, ‖covD S.bracket A j (fun z => C z i) y‖ ^ 2)
        + 2 * ‖S.bracket.toContinuousBilinearMap‖ ^ 2 * M ^ 2 * ∫ y, ‖C y‖ ^ 2 := by
  let P := covariantCurl S A C
  let Q (y : Torus2) := S.bracket (C y 0) (C y 1)
  let D (i j : Fin 2) := covD S.bracket A j (fun z => C z i)
  let G (y : Torus2) := ∑ i : Fin 2, ∑ j : Fin 2, ‖D i j y‖ ^ 2
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let proj (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hCc := continuous_of_continuous_comp_torusProj hC.continuous
  have hD (i j : Fin 2) : Continuous (D i j) :=
    continuous_covD_bracket S hA ((proj i).contDiff.comp hC) j
  have hP : Continuous P := (hD 1 0).sub (hD 0 1)
  have hQ : Continuous Q :=
    (S.bracket.toContinuousBilinearMap.continuous.comp ((proj 0).continuous.comp hCc)).clm_apply
      ((proj 1).continuous.comp hCc)
  have hG : Continuous G :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hD i j).norm.pow 2
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hSq (X Y : 𝔤) : (‖X‖ + ‖Y‖) ^ 2 ≤ 2 * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖X‖ - ‖Y‖)]
  have hCurlSq (y : Torus2) : ‖P y‖ ^ 2 ≤ 2 * G y := calc
    _ ≤ (‖D 1 0 y‖ + ‖D 0 1 y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (D 1 0 y) (D 0 1 y)) 2
    _ ≤ 2 * (‖D 1 0 y‖ ^ 2 + ‖D 0 1 y‖ ^ 2) := hSq _ _
    _ ≤ _ := by
      simp only [G, Fin.sum_univ_two]
      linarith only [sq_nonneg ‖D 0 0 y‖, sq_nonneg ‖D 1 1 y‖]
  have hBracketSq (y : Torus2) : ‖Q y‖ ^ 2 ≤ β ^ 2 * M ^ 2 * ‖C y‖ ^ 2 := by
    have hOp : ‖Q y‖ ≤ β * M * ‖C y‖ :=
      (S.bracket.toContinuousBilinearMap.le_opNorm₂ _ _).trans (by
        gcongr
        · exact (PiLp.norm_apply_le (C y) 0).trans (hM y)
        · exact PiLp.norm_apply_le (C y) 1)
    calc
      _ ≤ (β * M * ‖C y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hOp 2
      _ = _ := by simp only [mul_pow]
  have hPoint (y : Torus2) : ‖P y + Q y‖ ^ 2 ≤
      4 * G y + 2 * β ^ 2 * M ^ 2 * ‖C y‖ ^ 2 := calc
    _ ≤ (‖P y‖ + ‖Q y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ 2 * (‖P y‖ ^ 2 + ‖Q y‖ ^ 2) := hSq _ _
    _ ≤ _ := by linarith only [hCurlSq y, hBracketSq y]
  have hInt {f : Torus2 → ℝ} (hf : Continuous f) : Integrable f :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hGradInt := hInt (hG.const_mul 4)
  have hBracketInt : Integrable (fun y => 2 * β ^ 2 * M ^ 2 * ‖C y‖ ^ 2) :=
    hInt ((hCc.norm.pow 2).const_mul (2 * β ^ 2 * M ^ 2))
  calc
    _ ≤ ∫ y, 4 * G y + 2 * β ^ 2 * M ^ 2 * ‖C y‖ ^ 2 :=
      integral_mono (hInt ((hP.add hQ).norm.pow 2)) (hGradInt.add hBracketInt) hPoint
    _ = _ := by
      rw [integral_add hGradInt hBracketInt, integral_const_mul, integral_const_mul]

/-- Internal (L7621–7626). Integrate the componentwise bound from
`YMFlow/RoughComparison.lean:94,181` by the L² triangle inequality, then
sum the two ordered first derivatives. The constant function has L² norm
equal to its size times the square root of the torus volume
(`Deterministic/HiggsEvolution.lean:526`). The background term retains
coefficient one. The real integrands are integrable by C² slice regularity. -/
theorem exists_sum_sqrt_integral_covDTwoForm_curvature_add_le (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {B C : Torus2 → OneFormVal 𝔤},
      ContDiff ℝ 2 (B ∘ torusProj) → ContDiff ℝ 2 (C ∘ torusProj) →
      ∀ {M₀ M₁ M₂ : ℝ}, (∀ x, ‖C x‖ ≤ M₀) →
        (∀ x (i j : Fin 2), ‖covD S.bracket B i (fun y => C y j) x‖ ≤ M₁) →
        (∀ x (l i j : Fin 2),
          ‖covD S.bracket B l (covD S.bracket B i (fun y => C y j)) x‖ ≤ M₂) →
        (∑ i : Fin 2, Real.sqrt (∫ x,
          twoFormNorm (covDTwoForm S.bracket (B + C) i (curvature S (B + C)) x) ^ 2)) ≤
          (∑ i : Fin 2, Real.sqrt (∫ x,
            twoFormNorm (covDTwoForm S.bracket B i (curvature S B) x) ^ 2)) +
          K * ((M₂ + M₀ * M₁) * Real.sqrt ((volume (Set.univ : Set Torus2)).toReal) +
            M₀ * Real.sqrt (∫ x, twoFormNorm (curvature S (B + C) x) ^ 2)) := by
  let β := ‖S.bracket.toContinuousBilinearMap‖
  let k := max 2 (2 * β)
  have hk₂ : 2 ≤ k := le_max_left _ _
  have hkβ : 2 * β ≤ k := le_max_right _ _
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) hk₂
  refine ⟨2 * k, mul_pos (by norm_num) hk, ?_⟩
  intro B C hB hC M₀ M₁ M₂ h₀ h₁ h₂
  have hM₀ := (norm_nonneg _).trans (h₀ 0)
  have hM₁ := (norm_nonneg _).trans (h₁ 0 0 0)
  have hM₂ := (norm_nonneg _).trans (h₂ 0 0 0 0)
  let c := k * (M₂ + M₀ * M₁)
  let d := k * M₀
  have hc : 0 ≤ c := mul_nonneg hk.le (add_nonneg hM₂ (mul_nonneg hM₀ hM₁))
  have hd : 0 ≤ d := mul_nonneg hk.le hM₀
  let D (A : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) :=
    twoFormNorm (covDTwoForm S.bracket A i (curvature S A) x)
  let F (x : Torus2) := twoFormNorm (curvature S (B + C) x)
  have hDC {A : Torus2 → OneFormVal 𝔤} (hA : ContDiff ℝ 2 (A ∘ torusProj)) (i : Fin 2) :
      Continuous (D A i) := by
    simp only [D, twoFormNorm_covDTwoForm_curvature_eq_norm]
    exact (continuous_covD_bracket S (hA.of_le (by simp))
      (contDiff_curvature S (m := 1) hA 0 1) i).norm
  have hBC : ContDiff ℝ 2 ((B + C) ∘ torusProj) := hB.add hC
  have hF : Continuous F := by
    simp only [F, twoFormNorm_curvature_eq_norm]
    exact (continuous_curvature_zero_one S (hBC.of_le (by simp))).norm
  have hL₂ {f : Torus2 → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x) :
      lpNorm f 2 volume = Real.sqrt (∫ x, f x ^ 2) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two, fun x => Real.norm_of_nonneg (hf₀ x)]
  let g : Torus2 → ℝ := fun _ => c
  have hg : lpNorm g 2 volume = c * Real.sqrt ((volume (Set.univ : Set Torus2)).toReal) := by
    rw [lpNorm_const' (by norm_num) (by simp), measureReal_def, Real.norm_of_nonneg hc,
      Real.sqrt_eq_rpow]
    norm_num
  have hmem {f : Torus2 → ℝ} (hf : Continuous f) : MemLp f 2 volume :=
    hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hgLp : MemLp g 2 volume := memLp_const c
  have hF₀ (x : Torus2) : 0 ≤ F x := Real.sqrt_nonneg _
  have hD₀ (A : Torus2 → OneFormVal 𝔤) (i : Fin 2) (x : Torus2) :
      0 ≤ D A i x := Real.sqrt_nonneg _
  have hbound (i : Fin 2) (x : Torus2) : ‖D (B + C) i x‖ ≤ ((D B i + g) + d • F) x := by
    rw [Real.norm_of_nonneg (hD₀ _ _ _)]
    have hconst : 2 * M₂ + (β * M₁ * M₀ + β * M₀ * M₁) ≤ c := calc
      _ = 2 * M₂ + (2 * β) * (M₀ * M₁) := by ring
      _ ≤ k * M₂ + k * (M₀ * M₁) := by gcongr
      _ = c := (mul_add _ _ _).symm
    have hcoeff : β ≤ k :=
      (by linarith only [norm_nonneg S.bracket.toContinuousBilinearMap] : β ≤ 2 * β).trans hkβ
    calc
      _ ≤ D B i x + 2 * M₂ + (β * M₁ * M₀ + β * M₀ * M₁) + β * M₀ * F x :=
        twoFormNorm_covDTwoForm_curvature_add_le S hB hC i (h₀ x) (h₁ x) (h₂ x)
      _ = D B i x + (2 * M₂ + (β * M₁ * M₀ + β * M₀ * M₁)) + β * M₀ * F x := by ring
      _ ≤ _ := by
        change _ ≤ D B i x + c + (k * M₀) * F x
        exact add_le_add (add_le_add_right hconst _)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hM₀) (hF₀ x))
  have hi (i : Fin 2) : Real.sqrt (∫ x, D (B + C) i x ^ 2) ≤
      Real.sqrt (∫ x, D B i x ^ 2) + c * Real.sqrt ((volume (Set.univ : Set Torus2)).toReal) +
        d * Real.sqrt (∫ x, F x ^ 2) := by
    have hDLp := hmem (hDC hB i)
    have hsum := hDLp.add hgLp
    have hiLp := (lpNorm_mono_real (hsum.add ((hmem hF).const_smul d)) (hbound i)).trans
      (lpNorm_add_le hsum (by norm_num : (1 : ENNReal) ≤ 2))
    have htriangle := lpNorm_add_le (g := g) hDLp (by norm_num)
    have htriangle' := hiLp.trans (add_le_add_left htriangle _)
    rw [hL₂ (hDC hBC i) (hD₀ _ _), hL₂ (hDC hB i) (hD₀ _ _), hg,
      lpNorm_const_smul, hL₂ hF hF₀] at htriangle'
    simpa only [coe_nnnorm, Real.norm_of_nonneg hd] using htriangle'
  calc
    _ ≤ ∑ i : Fin 2, (Real.sqrt (∫ x, D B i x ^ 2) +
        c * Real.sqrt ((volume (Set.univ : Set Torus2)).toReal) +
        d * Real.sqrt (∫ x, F x ^ 2)) := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by
      change _ = (∑ i : Fin 2, Real.sqrt (∫ x, D B i x ^ 2)) +
        (2 * k) * ((M₂ + M₀ * M₁) * Real.sqrt ((volume (Set.univ : Set Torus2)).toReal) +
          M₀ * Real.sqrt (∫ x, F x ^ 2))
      simp only [Fin.sum_univ_two, c, d]
      ring

/-- Internal (L7583–7588, L7600–7604). Telescope the two arguments of
`(u,v) ↦ ⟪‖u‖² • u,v⟫`. Bound the cubic difference by factoring the
difference of squared norms, as in `Deterministic/ConnectionCorrection.lean:163`
(private proof reference). Apply Hölder to four L⁴ factors and use
`Deterministic/DecreaseEnergy.lean:744,760,817` as power and integration
patterns. The four `MemLp` hypotheses give integrability of the products
and finiteness of the L⁴ norms. The bound also controls the difference
of the absolute values appearing in the source. -/
theorem abs_integral_higgsCubicPairing_sub_le_L4 {u u' v v' : Torus2 → V}
    (hu : MemLp u 4 volume) (hu' : MemLp u' 4 volume)
    (hv : MemLp v 4 volume) (hv' : MemLp v' 4 volume) :
    let I (f g : Torus2 → V) := ∫ x, ‖f x‖ ^ 2 * inner ℝ (f x) (g x)
    let L (f : Torus2 → V) := lpNorm f 4 volume
    |I u v - I u' v'| ≤
      (L u + L u') ^ 2 * L (u - u') * L v + L u' ^ 3 * L (v - v') := by
  let U (a : V) := ‖a‖ ^ 2 • a
  have hcubic (a b : V) : ‖U a - U b‖ ≤ (‖a‖ + ‖b‖) ^ 2 * ‖a - b‖ := by
    have hsq : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := calc
      _ = |‖a‖ + ‖b‖| * |‖a‖ - ‖b‖| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) (by positivity)
    calc
      _ = ‖‖a‖ ^ 2 • (a - b) + (‖a‖ ^ 2 - ‖b‖ ^ 2) • b‖ := by
        congr 1
        simp only [U, smul_sub, sub_smul]
        abel
      _ ≤ ‖‖a‖ ^ 2 • (a - b)‖ + ‖(‖a‖ ^ 2 - ‖b‖ ^ 2) • b‖ := norm_add_le _ _
      _ ≤ ‖a‖ ^ 2 * ‖a - b‖ + ((‖a‖ + ‖b‖) * ‖a - b‖) * ‖b‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖a‖)]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hsq (norm_nonneg b)) _
      _ = (‖a‖ ^ 2 + (‖a‖ + ‖b‖) * ‖b‖) * ‖a - b‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        nlinarith only [mul_nonneg (norm_nonneg a) (norm_nonneg b)]
  have hhalf : (4 : ENNReal)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num,
      ENNReal.mul_inv (.inl (by norm_num)) (.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  -- After two L⁴ factors, the next product has exponent 4/3.
  let q : ENNReal := (2⁻¹ + 4⁻¹)⁻¹
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨hhalf⟩
  let _ : ENNReal.HolderTriple 2 4 q := ENNReal.HolderTriple.of 2 4
  let _ : ENNReal.HolderTriple q 4 1 := ⟨by
    simp only [q, inv_inv, add_assoc, hhalf, inv_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]⟩
  have hmul {p r s : ENNReal} [ENNReal.HolderTriple p r s] {f g : Torus2 → ℝ}
      (hf : MemLp f p volume) (hg : MemLp g r volume) :
      MemLp (f * g) s volume ∧ lpNorm (f * g) s volume ≤ lpNorm f p volume * lpNorm g r volume := by
    refine ⟨hf.mul hg, ?_⟩
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable)
  have hfour {a b c d : Torus2 → ℝ} (ha : MemLp a 4 volume) (hb : MemLp b 4 volume)
      (hc : MemLp c 4 volume) (hd : MemLp d 4 volume) :
      Integrable (a * b * c * d) volume ∧
        (∫ x, (a * b * c * d) x) ≤
          lpNorm a 4 volume * lpNorm b 4 volume * lpNorm c 4 volume * lpNorm d 4 volume := by
    obtain ⟨hab, h₂⟩ := hmul (s := 2) ha hb
    obtain ⟨habc, h₃⟩ := hmul (s := q) hab hc
    obtain ⟨habcd, h₄⟩ := hmul (s := 1) habc hd
    have hint := memLp_one_iff_integrable.mp habcd
    refine ⟨hint, ?_⟩
    calc
      _ ≤ ∫ x, ‖(a * b * c * d) x‖ := integral_mono hint hint.norm fun _ => le_abs_self _
      _ = lpNorm (a * b * c * d) 1 volume :=
        (lpNorm_one_eq_integral_norm hint.aestronglyMeasurable).symm
      _ ≤ _ := h₄.trans (mul_le_mul_of_nonneg_right
        (h₃.trans (mul_le_mul_of_nonneg_right h₂ lpNorm_nonneg)) lpNorm_nonneg)
  let N (f : Torus2 → V) (x : Torus2) := ‖f x‖
  let P (f g : Torus2 → V) (x : Torus2) := ‖f x‖ ^ 2 * inner ℝ (f x) (g x)
  have hInner : Continuous (fun p : V × V => inner ℝ p.1 p.2) := by
    simpa only [Function.comp_apply, LinearMap.toContinuousBilinearMap_apply, innerₗ_apply_apply]
      using
      (((innerₗ V).toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply
        continuous_snd)
  have hint {f g : Torus2 → V} (hf : MemLp f 4 volume) (hg : MemLp g 4 volume) :
      Integrable (P f g) volume := by
    have h := (hfour hf.norm hf.norm hf.norm hg.norm).1
    refine h.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (hf.aestronglyMeasurable.norm.pow 2).mul
        (hInner.comp_aestronglyMeasurable
          (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    · simp only [P, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖), Pi.mul_apply]
      rw [← pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg _)
  let f := N u + N u'
  let F := f * f * N (u - u') * N v
  let G := N u' * N u' * N u' * N (v - v')
  have hf : MemLp f 4 volume := hu.norm.add hu'.norm
  obtain ⟨hF, hFle⟩ := hfour hf hf (hu.sub hu').norm hv.norm
  obtain ⟨hG, hGle⟩ := hfour hu'.norm hu'.norm hu'.norm (hv.sub hv').norm
  have hpoint (x : Torus2) : ‖(P u v - P u' v') x‖ ≤ (F + G) x := by
    have hsplit : P u v x - P u' v' x =
        inner ℝ (U (u x) - U (u' x)) (v x) + inner ℝ (U (u' x)) (v x - v' x) := by
      simp only [P, U, inner_sub_left, inner_sub_right, real_inner_smul_left]
      ring
    rw [Pi.sub_apply, hsplit]
    calc
      _ ≤ ‖U (u x) - U (u' x)‖ * ‖v x‖ + ‖U (u' x)‖ * ‖v x - v' x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ ((‖u x‖ + ‖u' x‖) ^ 2 * ‖u x - u' x‖) * ‖v x‖ +
          ‖U (u' x)‖ * ‖v x - v' x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hcubic _ _) (norm_nonneg _)) le_rfl
      _ = (F + G) x := by
        have hnorm : ‖U (u' x)‖ = ‖u' x‖ ^ 2 * ‖u' x‖ := by
          simp only [U, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖u' x‖)]
        rw [hnorm]
        simp only [F, G, f, N, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, pow_two, mul_assoc]
  have hfle : lpNorm f 4 volume ≤ lpNorm u 4 volume + lpNorm u' 4 volume := by
    simpa only [f, N, lpNorm_norm hu.aestronglyMeasurable, lpNorm_norm hu'.aestronglyMeasurable]
      using (lpNorm_add_le (g := N u') hu.norm (by norm_num : (1 : ENNReal) ≤ 4))
  rw [lpNorm_norm (hu.sub hu').aestronglyMeasurable, lpNorm_norm hv.aestronglyMeasurable] at hFle
  rw [lpNorm_norm hu'.aestronglyMeasurable, lpNorm_norm (hv.sub hv').aestronglyMeasurable] at hGle
  change |(∫ x, P u v x) - ∫ x, P u' v' x| ≤ _
  rw [← integral_sub (hint hu hv) (hint hu' hv')]
  calc
    _ ≤ ∫ x, ‖(P u v - P u' v') x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (F + G) x :=
      integral_mono ((hint hu hv).sub (hint hu' hv')).norm (hF.add hG) hpoint
    _ = (∫ x, F x) + ∫ x, G x := integral_add hF hG
    _ ≤ _ := by
      dsimp only
      refine add_le_add (hFle.trans ?_) (hGle.trans_eq ?_)
      · rw [← pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ lpNorm_nonneg hfle 2) lpNorm_nonneg) lpNorm_nonneg
      · ring

/-- Internal (L7590–7594). The orthogonal action at each spatial point
preserves both the norm and the inner product
(`Frozen/Setting/YMHSetting.lean:48`). Rewrite the integrands pointwise.
Use `Deterministic/DecreaseEnergy.lean:844,876` as the analogous adjoint
action pattern. -/
theorem integral_higgsCubicPairing_gauge_eq (S : YMHSetting n 𝔤 V)
    (g : Torus2 → S.G) (u v : Torus2 → V) :
    (∫ x, ‖S.ρ (g x) (u x)‖ ^ 2 * inner ℝ (S.ρ (g x) (u x)) (S.ρ (g x) (v x))) =
      ∫ x, ‖u x‖ ^ 2 * inner ℝ (u x) (v x) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [(S.ρ (g x)).norm_map, (S.ρ (g x)).inner_map_map]

open Set in
open scoped ENNReal in
private theorem decreaseEnergy_timeNorms_sq_le {T : ℝ} {E W : ℝ → ℝ≥0∞}
    (hE : AEStronglyMeasurable E (volume.restrict (Ioc 0 T)))
    (hW : AEStronglyMeasurable W (volume.restrict (Ioc 0 T)))
    (hWeight : ∀ t ∈ Ioc 0 T, W t ^ 2 ≤ ENNReal.ofReal T * E t ^ 2) :
    eLpNorm E 1 (volume.restrict (Ioc 0 T)) ^ 2 + eLpNorm W 2 (volume.restrict (Ioc 0 T)) ^ 2 ≤
      (2 * ENNReal.ofReal T) * ∫⁻ t in Ioc 0 T, E t ^ 2 := by
  let μ := volume.restrict (Ioc 0 T)
  let L := ∫⁻ t, E t ^ 2 ∂μ
  have hL2 {f : ℝ → ℝ≥0∞} (hf : AEStronglyMeasurable f μ) :
      eLpNorm f 2 μ ^ 2 = (∫⁻ t, f t ^ 2 ∂μ) := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, enorm_eq_self] using
      eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) hf
  have hMass : (volume.restrict (Ioc 0 T)) univ = ENNReal.ofReal T := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hCS := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hE
  have hHalf : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [hMass, hHalf] at hCS
  have hu : eLpNorm E 1 μ ^ 2 ≤ ENNReal.ofReal T * L := by
    calc
      _ ≤ (eLpNorm E 2 μ * ENNReal.ofReal T ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' hCS 2
      _ = _ := by
        rw [mul_pow, hL2 hE, ← ENNReal.rpow_mul_natCast]
        norm_num [L, mul_comm]
  have hv : eLpNorm W 2 μ ^ 2 ≤ ENNReal.ofReal T * L := by
    dsimp only [L]
    rw [hL2 hW, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc hWeight
  rw [two_mul, add_mul]
  exact add_le_add hu hv

open Set in
open scoped TensorProduct in
/-- Internal, TeX L7534–7542. Use Cauchy–Schwarz in time and the upper bound on
the time weight to reduce both current norms to its unweighted dissipation. -/
theorem higgsCurrent_timeNorms_sq_le_dissipation (S : YMHSetting n 𝔤 V) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 0 < T →
      ∀ {A : ℝ → Torus2 → OneFormVal 𝔤} {h : ℝ → Torus2 → V},
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
        (Ioc 0 T ×ˢ univ) →
      ContDiffOn ℝ 1 (fun q : ℝ × (Fin 2 → ℝ) => h q.1 (torusProj q.2))
        (Ioc 0 T ×ˢ univ) →
      let act := (ContinuousLinearMap.coeLM ℝ).comp S.ρStar
      let J := fun t => deterministicHiggsCurrent S (A t) (h t)
      let μ := volume.restrict (Ioc 0 T)
      let u := eLpNorm (fun t => eLpNorm (J t) 2 volume) 1 μ
      let v := eLpNorm (fun t => eLpNorm (fun x => Real.sqrt t • J t x) 2 volume) 2 μ
      let d := ∫⁻ t in Ioc 0 T, ∫⁻ x : Torus2,
        ENNReal.ofReal (‖h t x‖ ^ 2 * ∑ i : Fin 2, ‖covD act (A t) i (h t) x‖ ^ 2)
      u ^ 2 + v ^ 2 ≤ ENNReal.ofReal (K * T) * d := by
  let C := 1 + symhBilConst S
  have hC : 0 < C := by dsimp [C]; linarith [symhBilConst_nonneg S]
  refine ⟨2 * C ^ 2, by positivity, ?_⟩
  intro T _hT A h hA hh act J μ u v d
  let E (t : ℝ) := eLpNorm (J t) 2 volume
  let W (t : ℝ) := eLpNorm (fun x => Real.sqrt t • J t x) 2 volume
  let D (t : ℝ) (x : Torus2) := ‖h t x‖ ^ 2 * ∑ i : Fin 2, ‖covD act (A t) i (h t) x‖ ^ 2
  have hPoint (t : ℝ) (x : Torus2) : ‖J t x‖ ^ 2 ≤ C ^ 2 * D t x := by
    dsimp only [D]
    rw [PiLp.norm_sq_eq_of_L2, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖bil S (h t x ⊗ₜ[ℝ] covD act (A t) i (h t) x)‖ ^ 2 ≤ _
    rw [← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hBC : symhBilConst S ≤ C := le_add_of_nonneg_left zero_le_one
    exact (norm_symhBil_tmul_le S _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (norm_nonneg _)) (norm_nonneg _))
  have hDeriv (i : Fin 2) :
      ContinuousOn (fun q : ℝ × (Fin 2 → ℝ) =>
        covD act (A q.1) i (h q.1) (torusProj q.2)) (Ioc 0 T ×ˢ univ) := by
    apply continuousOn_of_locally_continuousOn
    rintro ⟨t, y⟩ ht
    have ht' : t ∈ Ioc 0 T := ht.1
    have hl : 0 < t / 2 := by linarith [ht'.1]
    have hlT : t / 2 < T := by linarith [ht'.1, ht'.2]
    have hs : Icc (t / 2) T ×ˢ (univ : Set (Fin 2 → ℝ)) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (fun _ hr => ⟨hl.trans_le hr.1, hr.2⟩) Subset.rfl
    refine ⟨Prod.fst ⁻¹' Ioi (t / 2), isOpen_Ioi.preimage continuous_fst,
      show t / 2 < t by linarith [ht'.1], ?_⟩
    have hc := Proofs.contDiffOn_covD_torusLift act hlT (m := 0) (B := A) (u := h)
      (contDiffOn_zero.mpr (hA.continuousOn.mono hs)) (by simpa using hh.mono hs) i
    exact hc.continuousOn.mono fun q hq =>
      ⟨⟨(show t / 2 < q.1 from hq.2).le, hq.1.1.2⟩, mem_univ _⟩
  have hJ : Continuous (fun q : Ioc 0 T × Torus2 => J q.1 q.2) := by
    let β := ((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap
    have hh' := continuous_torusLift_slab (f := h) hh.continuousOn
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp (continuous_pi fun i => ?_)
    exact (β.continuous.comp hh').clm_apply
      (continuous_torusLift_slab (f := fun t => covD act (A t) i (h t)) (hDeriv i))
  have hSlice (t : ℝ) (ht : t ∈ Ioc 0 T) : Continuous (J t) :=
    hJ.along_snd (x := (⟨t, ht⟩ : Ioc 0 T))
  have hEnergy (t : ℝ) (ht : t ∈ Ioc 0 T) :
      E t = (∫⁻ x : Torus2, ENNReal.ofReal (‖J t x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
    change eLpNorm (J t) 2 volume = _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      (hSlice t ht).aestronglyMeasurable]
    simp [ENNReal.toReal_ofNat, ENNReal.ofReal_pow, ofReal_norm]
  have hE : AEStronglyMeasurable E μ := by
    have hc := continuousOn_torus_integral (f := fun t x => ‖J t x‖ ^ 2) (hJ.norm.pow 2)
    have hm := (ENNReal.continuous_rpow_const (y := 1 / 2)).comp_continuousOn
      (ENNReal.continuous_ofReal.comp_continuousOn hc)
    apply (hm.aemeasurable measurableSet_Ioc).aestronglyMeasurable.congr
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    dsimp only [Function.comp_apply]
    rw [hEnergy t ht, ofReal_integral_eq_lintegral_ofReal (f := fun x => ‖J t x‖ ^ 2)
      (integrable_torus_of_continuous ((hSlice t ht).norm.pow 2))
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖J t x‖)]
  have hW (t : ℝ) : W t = ENNReal.ofReal (Real.sqrt t) * E t := by
    simpa only [Pi.smul_def, Real.enorm_eq_ofReal (Real.sqrt_nonneg t)] using
      eLpNorm_const_smul (Real.sqrt t) (J t) 2 volume
  have hWm : AEStronglyMeasurable W μ := by
    rw [show W = _ from funext hW]
    exact ((ENNReal.continuous_ofReal.comp Real.continuous_sqrt).measurable.aemeasurable.mul
      hE.aemeasurable).aestronglyMeasurable
  have hWeight (t : ℝ) (ht : t ∈ Ioc 0 T) : W t ^ 2 ≤ ENNReal.ofReal T * E t ^ 2 := by
    rw [hW, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ht.1.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ht.2) _
  let L := ∫⁻ t, E t ^ 2 ∂μ
  have hLD : L ≤ ENNReal.ofReal (C ^ 2) * d := by
    change (∫⁻ t in Ioc 0 T, E t ^ 2) ≤
      ENNReal.ofReal (C ^ 2) * ∫⁻ t in Ioc 0 T, ∫⁻ x, ENNReal.ofReal (D t x)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    rw [hEnergy t ht, ← ENNReal.rpow_mul_natCast]
    norm_num only [Nat.cast_ofNat, div_mul_cancel₀ (1 : ℝ) (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg C)]
    exact ENNReal.ofReal_le_ofReal (hPoint t x)
  calc
    _ ≤ (2 * ENNReal.ofReal T) * L := decreaseEnergy_timeNorms_sq_le hE hWm hWeight
    _ ≤ (2 * ENNReal.ofReal T) * (ENNReal.ofReal (C ^ 2) * d) := mul_le_mul_right hLD _
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C ^ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      ac_rfl

end YangMillsGlobal

end
