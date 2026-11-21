module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TorusProj

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Prelim.GeometricIdentities
import YangMillsGlobal.SmoothData.TimeScaleEstimates
import YangMillsGlobal.YMFlow.CovariantIntegral
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Squared curvature energy under a perturbation

Internal helpers for `e:F_BS_expansion` in `Yang-Mills_Global.tex` L7352–7355.
The pointwise split is `curvature_add_connection` at `(0, 1)`.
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
theorem dissipation_absorb_core {γ₁ a κ ε : ℝ} (hγ : 4 < γ₁) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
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

end YangMillsGlobal

end
