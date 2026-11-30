/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerDecayWindow
public import YangMillsGlobal.Heat.CurvatureKernelBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import YangMillsGlobal.Heat.StationaryMehlerActualAnnulus
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantSmoothing

/-! # The quadratic error in the near–Yang–Mills comparison -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace YangMillsGlobal.Proofs

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

theorem abs_sum_inner_quadratic_sub_le
    (e : OrthonormalBasis ι ℝ E) (F A M : E →L[ℝ] E) :
    |(∑ j, inner ℝ (A (e j)) (F (A (e j)))) -
      (∑ j, inner ℝ (M (e j)) (F (M (e j))))| ≤
      (Fintype.card ι : ℝ) * ‖F‖ * ‖A - M‖ * (‖A‖ + ‖M‖) := by
  have hEach (j : ι) : ‖inner ℝ (A (e j)) (F (A (e j))) -
      inner ℝ (M (e j)) (F (M (e j)))‖ ≤ ‖F‖ * ‖A - M‖ * (‖A‖ + ‖M‖) := by
    let v := e j
    have hv : ‖v‖ = 1 := e.orthonormal.norm_eq_one j
    have ha : ‖A v‖ ≤ ‖A‖ := by simpa only [hv, mul_one] using A.le_opNorm v
    have hm : ‖M v‖ ≤ ‖M‖ := by simpa only [hv, mul_one] using M.le_opNorm v
    have hd : ‖(A - M) v‖ ≤ ‖A - M‖ := by
      simpa only [hv, mul_one] using (A - M).le_opNorm v
    have hA : ‖F (A v)‖ ≤ ‖F‖ * ‖A‖ :=
      (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg F))
    have hΔ : ‖F ((A - M) v)‖ ≤ ‖F‖ * ‖A - M‖ :=
      (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg F))
    change ‖inner ℝ (A v) (F (A v)) - inner ℝ (M v) (F (M v))‖ ≤ _
    have hSplit : inner ℝ (A v) (F (A v)) - inner ℝ (M v) (F (M v)) =
        inner ℝ ((A - M) v) (F (A v)) + inner ℝ (M v) (F ((A - M) v)) := by
      simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]
      ring
    rw [hSplit]
    calc
      _ ≤ ‖((A - M) v)‖ * ‖F (A v)‖ + ‖M v‖ * ‖F ((A - M) v)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ ‖A - M‖ * (‖F‖ * ‖A‖) + ‖M‖ * (‖F‖ * ‖A - M‖) :=
        add_le_add (mul_le_mul hd hA (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hm hΔ (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  rw [← Real.norm_eq_abs, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hEach j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring


/-- In dimension two the integral of the squared lag-normalized Gaussian
costs one inverse lag, as used in TeX 12736–12743. -/
theorem integral_sq_mehlerTorusGaussian_le {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) (x : Torus2) :
    (∫ y : Torus2, (Real.exp (-(c * dist x y ^ 2 / t)) / t) ^ 2) ≤
      Real.pi / (c * t) := by
  let d := t / (32 * c)
  have hd : 0 < d := div_pos ht (mul_pos (by norm_num) hc)
  have hGaussian := integral_exp_neg_dist_sq_le hd x
  have hRewrite :
      (∫ y : Torus2, (Real.exp (-(c * dist x y ^ 2 / t)) / t) ^ 2) =
        t⁻¹ ^ 2 * ∫ y : Torus2, Real.exp (-dist x y ^ 2 / (16 * d)) := by
    rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    have hExp : 2 * (-(c * dist x y ^ 2 / t)) = -dist x y ^ 2 / (16 * d) := by
      dsimp only [d]
      field_simp [ht.ne', hc.ne']
      ring
    rw [div_eq_mul_inv, mul_pow, pow_two (Real.exp _), ← Real.exp_add,
      ← two_mul, hExp, mul_comm]
  rw [hRewrite]
  calc
    _ ≤ t⁻¹ ^ 2 * (32 * Real.pi * d) := mul_le_mul_of_nonneg_left hGaussian (sq_nonneg _)
    _ = _ := by
      dsimp only [d]
      field_simp [ht.ne', hc.ne']

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pointwise error in the curvature quadratic trace of TeX 12736–12743 when
the transported, localized heat kernel is replaced by the Mehler model. -/
theorem exists_abs_stationaryMehler_quadratic_sub_le
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχ₁ : ∀ z, planeSq z ≤ (1 / 20 : ℝ) ^ 2 → χ z = 1)
    (hχN : ∀ z, |χ z| ≤ 1) :
    ∃ c K C : ℝ, 0 < c ∧ 0 < K ∧ 0 ≤ C ∧
      ∀ {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 (U : ℝ)) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q → (U : ℝ) ≤ 1 →
        ∀ {c₀ : ℝ},
          let Φ := (nearYangMillsCurvatureSize S U B).toReal
          let Υ := (nearYangMillsFlowNorm S U B).toReal
          (U : ℝ) * (1 + U * Φ) ^ 5 * Υ * (1 + U * Υ) ^ 5 ≤ c₀ → c₀ ≤ 1 →
          ∀ {a : ℝ} (ha : 0 < a) {b : ℝ≥0} (_hb : 0 < (b : ℝ)) (hab : a + b ≤ (U : ℝ)),
            ∀ (y : Fin 2 → ℝ) (x : Torus2),
              let _ : CompleteSpace (OneFormVal 𝔤) :=
                FiniteDimensional.complete ℝ (OneFormVal 𝔤)
              let z := centredCellLift y x - y
              let X := curvature S (B a) (torusProj y) 0 1
              let D := oneFormDiagonalAction S.bracket
              let hShift : IsYMFlowOn S (Icc 0 (b : ℝ)) (fun r => B (a + r)) :=
                (hB.comp_const_add a).mono fun _r hr =>
                  ⟨add_nonneg ha.le hr.1, (add_le_add le_rfl hr.2).trans hab⟩
              let P := transportAlongRay D
                (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
                (B := fun r => B (a + r)) (s := 0) (T := (b : ℝ))
                hShift.1.continuousOn y b z 1
              let A := χ z • P.adjoint.comp (q a (torusProj y) (a + b) x)
              let M := χ z • stationaryMehlerF (S.bracket X) (S.inner_bracket_left X) b z
              let F := curvatureHeatAction S.bracket (curvature S (B a) (torusProj y))
              let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
              |(∑ j, inner ℝ (A (e j)) (F (A (e j)))) -
                (∑ j, inner ℝ (M (e j)) (F (M (e j))))| ≤
                C * ‖X‖ * (c₀ + (b : ℝ) ^ (10 : ℕ)) * Real.exp (K * U * Φ) ^ 2 *
                  (Real.exp (-(c * dist x (torusProj y) ^ 2 / b)) / b) ^ 2 := by
  obtain ⟨C₀, Cᵣ, hC₀, hCᵣ, hErr⟩ :=
    exists_norm_stationaryMehler_rayRemainder_le_enclosingSourceNorm S hχ hχs hχ₁
  obtain ⟨H, hH, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  let Cb := ‖S.bracket.toContinuousBilinearMap‖
  let K := max C₀ (2 * Cb)
  let c := min C₀⁻¹ (1 / 8 : ℝ)
  let N := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ)
  let C := N * Cb * Cᵣ * (2 * H + 2 * Cᵣ)
  have hK : 0 < K := hC₀.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min (inv_pos.2 hC₀) (by norm_num)
  refine ⟨c, K, C, hc, hK, by dsimp only [C, N, Cb]; positivity, ?_⟩
  intro U B hB q hq hU₁ c₀ Φ Υ hSmall hc₀₁ a ha b hb hab y x _ z X D hShift P A M F e
  let Q := q a (torusProj y) (a + b) x
  let G := Real.exp (-(c * dist x (torusProj y) ^ 2 / b)) / (b : ℝ)
  let E := Real.exp (K * U * Φ)
  let ε := c₀ + (b : ℝ) ^ (10 : ℕ)
  have hbU : (b : ℝ) ≤ U := (le_add_of_nonneg_left ha.le).trans hab
  have hb₁ : (b : ℝ) ≤ 1 := hbU.trans hU₁
  have hΦ : 0 ≤ Φ := ENNReal.toReal_nonneg
  have hΥ : 0 ≤ Υ := ENNReal.toReal_nonneg
  have hc₀ : 0 ≤ c₀ := (show 0 ≤ (U : ℝ) * (1 + U * Φ) ^ 5 * Υ *
    (1 + U * Υ) ^ 5 by positivity).trans hSmall
  have hε₀ : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε₂ : ε ≤ 2 := by
    have hp := pow_le_one₀ b.coe_nonneg hb₁ (n := 10)
    dsimp only [ε]
    linarith
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hG : 0 ≤ G := div_nonneg (Real.exp_nonneg _) hb.le
  have hF : ‖F‖ ≤ Cb * ‖X‖ := by
    have hh := norm_curvatureHeatPotential_bracket_le S (B a) (torusProj y)
    change ‖(2 : ℝ) • F‖ ≤ 2 * Cb * ‖X‖ at hh
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
    linarith only [hh]
  obtain ⟨hΦTop, _⟩ := nearYangMills_sourceNorms_ne_top_of_isYMFlowOn S (hb.trans_le hbU) hB
  have hPoint (r : ℝ) (hr : r ∈ Icc 0 (U : ℝ)) (u : Torus2) :
      ‖curvature S (B r) u 0 1‖ ≤ Φ := by
    apply (ENNReal.ofReal_le_iff_le_toReal hΦTop).1
    rw [ofReal_norm]
    exact le_iSup (fun p : Icc 0 (U : ℝ) × Torus2 => ‖curvature S (B p.1) p.2 0 1‖ₑ)
      (⟨r, hr⟩, u)
  let I := ∫ r in a..a + b, ⨆ u : Torus2, ‖curvature S (B r) u 0 1‖
  have hI : I ≤ (b : ℝ) * Φ := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := a + b) (C := Φ) (f := fun r => ⨆ u : Torus2, ‖curvature S (B r) u 0 1‖)
      (fun r hr => by
        rw [uIoc_of_le (le_add_of_nonneg_right hb.le)] at hr
        rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)]
        exact ciSup_le fun u => hPoint r ⟨ha.le.trans hr.1.le, hr.2.trans hab⟩ u)
    refine (le_abs_self I).trans ?_
    simpa only [I, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hb, mul_comm] using hh
  have hExpQ : Real.exp (2 * Cb * I) ≤ E := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (2 * Cb) * ((b : ℝ) * Φ) :=
        mul_le_mul_of_nonneg_left hI (by dsimp only [Cb]; positivity)
      _ ≤ K * (U * Φ) :=
        mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_right hbU hΦ)
          (by positivity) hK.le
      _ = K * U * Φ := by ring
  have hHeat : torusHeatKernel b (x - torusProj y) ≤ H * G := by
    refine (hFlat hb hb₁ _).trans ?_
    rw [← dist_eq_norm, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hH.le
    apply div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hb.le
    have hh : -dist x (torusProj y) ^ 2 / (8 * b) =
        -((1 / 8 : ℝ) * dist x (torusProj y) ^ 2 / b) := by
      rw [div_mul_eq_div_div]
      ring
    rw [hh]
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) hb.le)
  have hQ : ‖Q‖ ≤ H * E * G := by
    have h := norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
      (hB.mono Ioc_subset_Icc_self) hq ha (lt_add_of_pos_right _ hb) hab (torusProj y) x
    rw [add_sub_cancel_left] at h
    refine h.trans ((mul_le_mul hExpQ hHeat (torusHeatKernel_pos hb _).le hE).trans_eq ?_)
    ring
  have hP : ‖P.adjoint.comp Q‖ ≤ ‖Q‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [ContinuousLinearMap.comp_apply, norm_adjoint_transportAlongRay_apply
      D (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
      hShift.1.continuousOn y z (by simpa only [sub_zero] using
        (show (b : ℝ) ∈ Icc (0 : ℝ) b from ⟨hb.le, le_rfl⟩))]
    exact Q.le_opNorm v
  have hA : ‖A‖ ≤ H * E * G := by
    dsimp only [A]
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hχN z) hP (norm_nonneg _) zero_le_one).trans
      (by simpa only [one_mul] using hQ)
  have hDist : dist x (torusProj y) ^ 2 ≤ planeSq z := by
    rw [dist_eq_norm, ← norm_centredCellLift_sub]
    exact norm_sq_le_planeSq z
  have hErrG : Real.exp (-(C₀⁻¹ * planeSq z / b)) ≤
      Real.exp (-(c * dist x (torusProj y) ^ 2 / b)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul (min_le_left _ _) hDist (sq_nonneg _) (inv_nonneg.2 hC₀.le)) hb.le))
  have hErrE : Real.exp (C₀ * U * Φ) ≤ E := by
    apply Real.exp_le_exp.mpr
    gcongr
    exact le_max_left _ _
  have hΔ : ‖A - M‖ ≤ Cᵣ * ε * E * G := by
    have h := hErr hB hq hU₁ hSmall ha hb hab y x
    have hh : ‖A - M‖ ≤ Cᵣ * ε * Real.exp (C₀ * U * Φ) *
        (b : ℝ) ^ (-1 : ℝ) * Real.exp (-(C₀⁻¹ * planeSq z / b)) := by
      simpa only [A, M, Q, smul_sub, ε] using h
    refine hh.trans ?_
    rw [Real.rpow_neg_one]
    calc
      _ ≤ Cᵣ * ε * E * (b : ℝ)⁻¹ * Real.exp (-(c * dist x (torusProj y) ^ 2 / b)) := by
        gcongr
      _ = _ := by
        dsimp only [G]
        simp only [div_eq_mul_inv]
        ring
  have hM : ‖M‖ ≤ ‖A‖ + ‖A - M‖ := by
    conv_lhs => rw [show M = A - (A - M) by abel]
    exact norm_sub_le _ _
  have hSum : ‖A‖ + ‖M‖ ≤ (2 * H + 2 * Cᵣ) * E * G := by
    calc
      _ ≤ H * E * G + (H * E * G + Cᵣ * ε * E * G) :=
        add_le_add hA (hM.trans (add_le_add hA hΔ))
      _ ≤ H * E * G + (H * E * G + Cᵣ * 2 * E * G) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ N * ‖F‖ * ‖A - M‖ * (‖A‖ + ‖M‖) := by
      simpa only [Fintype.card_fin, N] using abs_sum_inner_quadratic_sub_le e F A M
    _ ≤ N * (Cb * ‖X‖) * (Cᵣ * ε * E * G) * ((2 * H + 2 * Cᵣ) * E * G) := by
      gcongr
    _ = _ := by dsimp only [C, ε, E, G]; ring

end YangMillsGlobal.Proofs
