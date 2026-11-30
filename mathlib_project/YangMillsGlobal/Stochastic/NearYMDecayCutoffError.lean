/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Heat.StationaryMehlerSourceNorm
public import YangMillsGlobal.Heat.CurvatureKernelBounds

import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Stochastic.ShiftedLinearField

/-! # Spatial cutoff error for the actual terminal curvature trace -/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Interval NNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A pointwise curvature component is bounded by its enclosing slab size. -/
theorem norm_curvature01_le_enclosingCurvatureSize
    (S : YMHSetting n 𝔤 V) {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 (U : ℝ)) B) (hU : 0 < (U : ℝ))
    {a : ℝ} (ha : a ∈ Icc 0 (U : ℝ)) (x : Torus2) :
    ‖curvature S (B a) x 0 1‖ ≤ (nearYangMillsCurvatureSize S U B).toReal := by
  have hΦ := (nearYangMills_sourceNorms_ne_top_of_isYMFlowOn S hU hB).1
  apply (ENNReal.ofReal_le_iff_le_toReal hΦ).1
  rw [ofReal_norm]
  exact le_iSup (fun p : Icc 0 (U : ℝ) × Torus2 => ‖curvature S (B p.1) p.2 0 1‖ₑ)
    (⟨a, ha⟩, x)

/-- The actual terminal kernel has the Gaussian bound with the enclosing
slab curvature size in the exponential. -/
theorem exists_norm_isCovHeatKernelCurv_le_gaussian_sourceCurvature (S : YMHSetting n 𝔤 V) :
    ∃ H : ℝ, 0 < H ∧ ∀ {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Icc 0 (U : ℝ)) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      IsCovHeatKernelCurv S S.bracket U B q → (U : ℝ) ≤ 1 →
      ∀ {a : ℝ}, a ∈ Ioo 0 (U : ℝ) → ∀ y x : Torus2,
      let Φ := (nearYangMillsCurvatureSize S U B).toReal
      let τ := (U : ℝ) - a
      ‖q a y U x‖ ≤ H * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * U * Φ) *
        (Real.exp (-‖x - y‖ ^ 2 / (8 * τ)) / τ) := by
  obtain ⟨H, hH, hHeat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
  refine ⟨H, hH, ?_⟩
  intro U B hB q hq hU a ha y x Φ τ
  have hτ : 0 < τ := sub_pos.mpr ha.2
  have hτU : τ ≤ U := sub_le_self _ ha.1.le
  let J := ∫ r in a..(U : ℝ), ⨆ u : Torus2, ‖curvature S (B r) u 0 1‖
  have hJ : J ≤ τ * Φ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := (U : ℝ)) (C := Φ) (f := fun r => ⨆ u : Torus2, ‖curvature S (B r) u 0 1‖)
      (fun r hr => by
        rw [uIoc_of_le ha.2.le] at hr
        rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)]
        exact ciSup_le fun u => norm_curvature01_le_enclosingCurvatureSize S hB
          (ha.1.trans ha.2) ⟨ha.1.le.trans hr.1.le, hr.2⟩ u)
    exact (le_abs_self J).trans (by
      simpa only [J, τ, Real.norm_eq_abs, abs_of_pos hτ, mul_comm] using h)
  have hE : Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * J) ≤
      Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * U * Φ) := by
    apply Real.exp_le_exp.mpr
    rw [mul_assoc (2 * ‖S.bracket.toContinuousBilinearMap‖)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hJ.trans (mul_le_mul_of_nonneg_right hτU ENNReal.toReal_nonneg)
  have hQ := norm_isCovHeatKernelCurv_bracket_le_torusHeatKernel S
    (hB.mono Ioc_subset_Icc_self) hq ha.1 ha.2 le_rfl y x
  refine hQ.trans ((mul_le_mul hE (hHeat hτ (hτU.trans hU) (x - y))
    (torusHeatKernel_pos hτ _).le (Real.exp_pos _).le).trans_eq ?_)
  ring

/-- The omitted part of the actual terminal curvature trace lies outside
the plateau and is exponentially small in the enclosing time. -/
theorem exists_abs_terminalCurvatureTrace_sub_cutoff_le
    (S : YMHSetting n 𝔤 V) {χ : (Fin 2 → ℝ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hχNear : ∀ z, ‖z‖ < r → χ z = 1) (hχN : ∀ z, |χ z| ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ {U : ℝ≥0} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Icc 0 (U : ℝ)) B →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q → (U : ℝ) ≤ 1 →
        ∀ {a : ℝ}, a ∈ Ioo 0 (U : ℝ) → ∀ (y : Fin 2 → ℝ) (x : Torus2),
          let z := centredCellLift y x - y
          let Q := q a (torusProj y) U x
          let A := χ z • Q
          let F := curvatureHeatAction S.bracket (curvature S (B U) x)
          let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
          let Φ := (nearYangMillsCurvatureSize S U B).toReal
          |(∑ j, inner ℝ (Q (e j)) (F (Q (e j)))) -
            (∑ j, inner ℝ (A (e j)) (F (A (e j))))| ≤
            C * Φ * Real.exp (2 * ‖S.bracket.toContinuousBilinearMap‖ * U * Φ) ^ 2 *
              Real.exp (-(c / U)) := by
  obtain ⟨H, hH, hQbound⟩ := exists_norm_isCovHeatKernelCurv_le_gaussian_sourceCurvature S
  let c := r ^ 2 / 8
  let b := ‖S.bracket.toContinuousBilinearMap‖
  let N := (Module.finrank ℝ (OneFormVal 𝔤) : ℝ)
  let C := N * b * H ^ 2 * (2 / c ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hC : 0 ≤ C := by dsimp only [C, N, b]; positivity
  refine ⟨c, C, hc, hC, ?_⟩
  intro U B hB q hq hU a ha y x z Q A F e Φ
  let τ := (U : ℝ) - a
  let E := Real.exp (2 * b * U * Φ)
  have hτ : 0 < τ := sub_pos.mpr ha.2
  have hτU : τ ≤ U := sub_le_self _ ha.1.le
  have hU₀ := ha.1.trans ha.2
  have hΦ : 0 ≤ Φ := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  by_cases hχ : χ z = 1
  · simp only [A, hχ, one_smul, sub_self, abs_zero]
    positivity
  have hz : r ≤ ‖x - torusProj y‖ := by
    rw [← norm_centredCellLift_sub]
    exact le_of_not_gt (fun h => hχ (hχNear z h))
  have hExp : Real.exp (-‖x - torusProj y‖ ^ 2 / (8 * τ)) ≤ Real.exp (-(c / τ)) := by
    apply Real.exp_le_exp.mpr
    have hs := pow_le_pow_left₀ hr.le hz 2
    change -‖x - torusProj y‖ ^ 2 / (8 * τ) ≤ -((r ^ 2 / 8) / τ)
    rw [neg_div, neg_le_neg_iff]
    simpa only [div_div] using div_le_div_of_nonneg_right hs (show 0 ≤ 8 * τ by positivity)
  have hQ : ‖Q‖ ≤ H * E * (Real.exp (-(c / τ)) / τ) :=
    (hQbound hB hq hU ha (torusProj y) x).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hExp hτ.le) (by positivity))
  have hPoly : (c / τ) ^ 2 / 2 ≤ Real.exp (c / τ) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c / τ) (by positivity) 2
  have hGauss : (Real.exp (-(c / τ)) / τ) ^ 2 ≤ (2 / c ^ 2) * Real.exp (-(c / U)) := by
    have hInv : 1 / τ ^ 2 ≤ (2 / c ^ 2) * Real.exp (c / τ) := by
      calc
        _ = (2 / c ^ 2) * ((c / τ) ^ 2 / 2) := by field_simp [hτ.ne', hc.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hPoly (by positivity)
    calc
      _ = (1 / τ ^ 2) * Real.exp (-(c / τ) + -(c / τ)) := by rw [Real.exp_add, div_pow]; ring
      _ ≤ ((2 / c ^ 2) * Real.exp (c / τ)) *
          Real.exp (-(c / τ) + -(c / τ)) :=
        mul_le_mul_of_nonneg_right hInv (Real.exp_pos _).le
      _ = (2 / c ^ 2) * Real.exp (-(c / τ)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (div_le_div_of_nonneg_left hc.le hτ hτU))) (by positivity)
  have hCurv : ‖curvature S (B U) x 0 1‖ ≤ Φ :=
    norm_curvature01_le_enclosingCurvatureSize S hB hU₀ ⟨U.coe_nonneg, le_rfl⟩ x
  have hF (w : OneFormVal 𝔤) : ‖F w‖ ≤ (b * Φ) * ‖w‖ := by
    have hOp := (curvatureHeatPotential S S.bracket (B U) x).le_opNorm w
    have hPot := norm_curvatureHeatPotential_bracket_le S (B U) x
    have hTwo : ‖(2 : ℝ) • F w‖ ≤
        (2 * b * ‖curvature S (B U) x 0 1‖) * ‖w‖ :=
      hOp.trans (mul_le_mul_of_nonneg_right hPot (norm_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hTwo
    have hBound : ‖F w‖ ≤ (b * ‖curvature S (B U) x 0 1‖) * ‖w‖ :=
      by linarith only [hTwo]
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCurv hb) (norm_nonneg _))
  let f (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) := inner ℝ (Q (e j)) (F (Q (e j)))
  have hTrace : |∑ j, f j| ≤ N * (b * Φ * ‖Q‖ ^ 2) := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑ j, ‖f j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (Module.finrank ℝ (OneFormVal 𝔤)), b * Φ * ‖Q‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hv : ‖Q (e j)‖ ≤ ‖Q‖ := by
          simpa only [e.orthonormal.norm_eq_one, mul_one] using Q.le_opNorm (e j)
        calc
          ‖f j‖ ≤ ‖Q (e j)‖ * ‖F (Q (e j))‖ := norm_inner_le_norm _ _
          _ ≤ ‖Q (e j)‖ * ((b * Φ) * ‖Q (e j)‖) :=
            mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)
          _ = (b * Φ) * ‖Q (e j)‖ ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
            (mul_nonneg hb hΦ)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]
  have hScale : (∑ j, inner ℝ (A (e j)) (F (A (e j)))) = χ z ^ 2 * ∑ j, f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, smul_apply, map_smul, real_inner_smul_left,
      real_inner_smul_right, f]
    ring
  have hχSq : χ z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hχN z)
  have hχLoss : |1 - χ z ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hχSq)]
    exact sub_le_self _ (sq_nonneg _)
  change |(∑ j, f j) - (∑ j, inner ℝ (A (e j)) (F (A (e j))))| ≤ _
  rw [hScale, ← one_sub_mul, abs_mul]
  calc
    _ ≤ 1 * (N * (b * Φ * ‖Q‖ ^ 2)) :=
      mul_le_mul hχLoss hTrace (abs_nonneg _) zero_le_one
    _ ≤ 1 * (N * (b * Φ * ((H * E) ^ 2 * ((2 / c ^ 2) * Real.exp (-(c / U)))))) := by
      have hStep : ‖Q‖ ^ 2 ≤ (H * E) ^ 2 * ((2 / c ^ 2) * Real.exp (-(c / U))) := calc
        ‖Q‖ ^ 2 ≤ (H * E * (Real.exp (-(c / τ)) / τ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg Q) hQ 2
        _ = (H * E) ^ 2 * (Real.exp (-(c / τ)) / τ) ^ 2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hGauss (sq_nonneg (H * E))
      gcongr
    _ = _ := by dsimp only [C, E]; ring
end YangMillsGlobal.Proofs
