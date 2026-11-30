/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerSourceNorm
public import YangMillsGlobal.Stochastic.NearYMDecayTerminalTransport
public import YangMillsGlobal.Stochastic.ShiftedLinearField

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Real.Pi.Bounds
import YangMillsGlobal.Heat.StationaryMehlerClosedSourceTransport
import YangMillsGlobal.Stochastic.NearYMDecayCutoffError

/-! # The Gaussian bound on the transported curvature trace error -/

public section

open Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace YangMillsGlobal.Proofs

private theorem linear_displacement_mul_gaussian_sq_le {τ d : ℝ} (hτ : 0 < τ) :
    (1 + 2 * d / Real.sqrt τ) * (Real.exp (-d ^ 2 / (8 * τ)) / τ) ^ 2 ≤
      8 * (Real.exp (-d ^ 2 / (16 * τ)) / τ) ^ 2 := by
  let u := d / Real.sqrt τ
  have hu : u ^ 2 = d ^ 2 / τ := by
    dsimp only [u]
    rw [div_pow, Real.sq_sqrt hτ.le]
  have hlin : 1 + 2 * d / Real.sqrt τ ≤ 8 * (1 + u ^ 2 / 8) := by
    rw [mul_div_assoc]
    change 1 + 2 * u ≤ 8 * (1 + u ^ 2 / 8)
    nlinarith [sq_nonneg (u - 1)]
  have hE : 1 + u ^ 2 / 8 ≤ Real.exp (u ^ 2 / 8) := by
    rw [add_comm]
    exact Real.add_one_le_exp (u ^ 2 / 8)
  have h₁ : Real.exp (-d ^ 2 / (8 * τ)) ^ 2 = Real.exp (-(d ^ 2 / (4 * τ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h₂ : Real.exp (-d ^ 2 / (16 * τ)) ^ 2 = Real.exp (-(d ^ 2 / (8 * τ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ (8 * Real.exp (u ^ 2 / 8)) * (Real.exp (-d ^ 2 / (8 * τ)) / τ) ^ 2 :=
      mul_le_mul_of_nonneg_right (hlin.trans (mul_le_mul_of_nonneg_left hE (by norm_num)))
        (sq_nonneg _)
    _ = _ := by
      rw [hu, div_pow, div_pow, h₁, h₂, mul_assoc, ← mul_div_assoc, ← Real.exp_add]
      congr 3
      ring

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The actual localized terminal trace changes by the enclosing flow norm
times a squared torus Gaussian when transported back to the source curvature
(TeX L12717–12728). -/
theorem exists_abs_terminalCurvatureTrace_sub_transported_le
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ}
    (hχs : tsupport χ ⊆ {z | planeSq z ≤ (1 / 10 : ℝ) ^ 2})
    (hχN : ∀ z, |χ z| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤}
        (hB : IsYMFlowOn S (Icc 0 (U : ℝ)) B)
        {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q → (U : ℝ) ≤ 1 →
        ∀ {a : ℝ} (ha : a ∈ Ioo 0 (U : ℝ)) (y : Fin 2 → ℝ) (x : Torus2),
          let _ : CompleteSpace (OneFormVal 𝔤) := FiniteDimensional.complete ℝ (OneFormVal 𝔤)
          let z := centredCellLift y x - y
          let τ := (U : ℝ) - a
          let hShift : IsYMFlowOn S (Icc 0 τ) (fun t => B (a + t)) :=
            (hB.comp_const_add a).mono fun _r hr =>
              ⟨add_nonneg ha.1.le hr.1, (add_le_add le_rfl hr.2).trans_eq (add_sub_cancel _ _)⟩
          let P := transportAlongRay (oneFormDiagonalAction S.bracket)
            (oneFormDiagonalAction_inner_skew S.bracket S.inner_bracket_left)
            (B := fun t => B (a + t)) (s := 0) (T := τ)
            hShift.1.continuousOn y τ z 1
          let Q := χ z • q a (torusProj y) U x
          let A := P.adjoint.comp Q
          let Ft := curvatureHeatAction S.bracket (curvature S (B U) x)
          let Fs := curvatureHeatAction S.bracket (curvature S (B a) (torusProj y))
          let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
          let Φ := (nearYangMillsCurvatureSize S U B).toReal
          let Υ := (nearYangMillsFlowNorm S U B).toReal
          |(∑ j, inner ℝ (Q (e j)) (Ft (Q (e j)))) -
            (∑ j, inner ℝ (A (e j)) (Fs (A (e j))))| ≤
            C * Υ * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * U * Φ) ^ 2 *
              (Real.exp (-‖x - torusProj y‖ ^ 2 / (16 * τ)) / τ) ^ 2 := by
  obtain ⟨H, hH, hGaussian⟩ := exists_norm_isCovHeatKernelCurv_le_gaussian_sourceCurvature S
  let K := ‖S.bracket.toContinuousBilinearMap‖
  let N := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ)
  let C := 8 * N * K * H ^ 2
  refine ⟨C, by dsimp only [C, N, K]; positivity, ?_⟩
  intro U B hB q hq hU a ha y x _ z τ hShift P Q A Ft Fs e Φ Υ
  have hτ : 0 < τ := sub_pos.mpr ha.2
  have hτU : τ ≤ U := sub_le_self _ ha.1.le
  have hU₀ : 0 < (U : ℝ) := ha.1.trans ha.2
  have hΥ : 0 ≤ Υ := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  by_cases hχ : χ z = 0
  · simp only [Q, A, hχ, zero_smul, ContinuousLinearMap.comp_zero,
      zero_apply, map_zero, inner_zero_left, Finset.sum_const_zero,
      sub_self, abs_zero]
    positivity
  have hNormz : ‖z‖ ≤ (1 / 10 : ℝ) :=
    (sq_le_sq₀ (norm_nonneg z) (by norm_num)).mp
      ((norm_sq_le_planeSq z).trans (hχs (subset_tsupport χ (Function.mem_support.mpr hχ))))
  have hz (i : Fin 2) : |z i| < Real.pi := by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm z i).trans hNormz).trans_lt (by linarith [Real.pi_gt_three])
  let d := ‖x - torusProj y‖
  let b := Υ / U
  let c := Υ / Real.sqrt U
  let F (r : ℝ) (w : Torus2) := curvature S (B r) w 0 1
  obtain ⟨hGrad, hTime⟩ := nearYangMills_derivative_bounds_of_isYMFlowOn S hU₀ hB
  have hLag : a + τ = (U : ℝ) := add_sub_cancel _ _
  have hIn (s : ℝ) (hs : s ∈ Ioo 0 τ) : a + s ∈ Ioo 0 (U : ℝ) :=
    ⟨add_pos ha.1 hs.1, by linarith only [hs.2, hLag]⟩
  have hT (s : ℝ) (hs : s ∈ Ioo 0 τ) (w : Torus2) :
      ‖deriv (fun r => curvature S (B (a + r)) w 0 1) s‖ ≤ b := by
    change ‖deriv (fun r => F (a + r) w) s‖ ≤ Υ / U
    rw [deriv_comp_const_add (fun r => F r w) a s]
    exact (le_div_iff₀ hU₀).2 (by
      simpa only [mul_comm (U : ℝ)] using hTime (a + s) (hIn s hs) w)
  have hS (s : ℝ) (hs : s ∈ Ioo 0 τ) (w : Torus2) (i : Fin 2) :
      ‖covD S.bracket (B (a + s)) i (fun z => curvature S (B (a + s)) z 0 1) w‖ ≤ c := by
    have h := (le_div_iff₀ (Real.sqrt_pos.2 hU₀)).2 (by
      simpa only [mul_comm (Real.sqrt U)] using hGrad (a + s) (hIn s hs) w)
    exact (PiLp.norm_apply_le (covariantGradient S.bracket (B (a + s)) (F (a + s)) w) i).trans h
  have hProj : torusProj (y + z) = x := by
    dsimp only [z]
    rw [add_sub_cancel, torusProj_centredCellLift]
  have hF (v : OneFormVal 𝔤) :
      curvAct S S.bracket (B (a + τ)) (torusProj (y + z)) v = Ft v := by
    rw [hLag, hProj]
    rfl
  have hFs (v : OneFormVal 𝔤) :
      rotBlock (S.bracket (curvature S (B (a + 0)) (torusProj y) 0 1)) v = Fs v := by
    rw [add_zero]
    exact (curvAct_eq_rotBlock S S.bracket (B a) (torusProj y) v).symm
  have hRay := abs_terminalCurvatureTrace_sub_inverseRay_le S hShift hτ y z hz hT hS e Q
  dsimp only at hRay
  simp_rw [hF, hFs] at hRay
  let L := τ * b + (∑ i : Fin 2, |z i|) * c
  have hL : 0 ≤ L := by dsimp only [L, b, c]; positivity
  have hTra : τ * b ≤ Υ := calc
    _ ≤ (U : ℝ) * b := mul_le_mul_of_nonneg_right hτU (by dsimp only [b]; positivity)
    _ = _ := by dsimp only [b]; field_simp
  have hSpace : (∑ i : Fin 2, |z i|) * c ≤ Υ * (2 * d / Real.sqrt τ) := by
    have hSum : (∑ i : Fin 2, |z i|) ≤ 2 * d := by
      have hNorm : ‖z‖ = d := norm_centredCellLift_sub y x
      calc
        _ ≤ ∑ _i : Fin 2, ‖z‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
        _ = _ := by rw [hNorm]; simp [two_mul]
    have hRecip : c ≤ Υ / Real.sqrt τ :=
      div_le_div_of_nonneg_left hΥ (Real.sqrt_pos.2 hτ) (Real.sqrt_le_sqrt hτU)
    calc
      _ ≤ (2 * d) * (Υ / Real.sqrt τ) :=
        mul_le_mul hSum hRecip (by dsimp only [c]; positivity) (by dsimp only [d]; positivity)
      _ = _ := by ring
  have hWeight : L ≤ Υ * (1 + 2 * d / Real.sqrt τ) :=
    (add_le_add hTra hSpace).trans_eq (by ring)
  let E := Real.exp (2 * K * U * Φ)
  let G := Real.exp (-d ^ 2 / (8 * τ)) / τ
  let G' := Real.exp (-d ^ 2 / (16 * τ)) / τ
  let q₀ := q a (torusProj y) U x
  have hQ : ‖Q‖ ≤ ‖q₀‖ := by
    change ‖χ z • q₀‖ ≤ ‖q₀‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg q₀) (hχN z)
  have hQb : ‖Q‖ ≤ H * E * G := hQ.trans (hGaussian hB hq hU ha (torusProj y) x)
  have hQS : ‖Q‖ ^ 2 ≤ (H * E) ^ 2 * G ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg Q) hQb 2).trans_eq (mul_pow _ _ _)
  have hAbsorb : (1 + 2 * d / Real.sqrt τ) * G ^ 2 ≤ 8 * G' ^ 2 :=
    linear_displacement_mul_gaussian_sq_le hτ
  calc
    _ ≤ N * (K * L * ‖Q‖ ^ 2) := by
      simpa only [Fintype.card_fin] using hRay
    _ ≤ N * (K * (Υ * (1 + 2 * d / Real.sqrt τ)) * ((H * E) ^ 2 * G ^ 2)) := by
      gcongr
    _ = N * K * Υ * (H * E) ^ 2 * ((1 + 2 * d / Real.sqrt τ) * G ^ 2) := by ring
    _ ≤ N * K * Υ * (H * E) ^ 2 * (8 * G' ^ 2) :=
      mul_le_mul_of_nonneg_left hAbsorb (by positivity)
    _ = _ := by dsimp only [C, E, G']; ring

end YangMillsGlobal.Proofs
