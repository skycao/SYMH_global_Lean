/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CylindricalKernelLollipopRows

import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Stochastic.CylindricalKernelChaining

/-! # Covariant lollipop point moments and fixed-terminal increments

On a positive-lag heat rectangle, all covariant rows lie in the same
cylindrical closure. Increments along a fixed terminal time are supported
on the difference of the two integration windows. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace YangMillsGlobal

private theorem sqrt_sum_sq_le_card_mul {ι : Type*} [Fintype ι] {u : ι → ℝ} {D : ℝ}
    (h₀ : ∀ i, 0 ≤ u i) (hD : 0 ≤ D) (h : ∀ i, u i ≤ D) :
    Real.sqrt (∑ i, u i ^ 2) ≤ Real.sqrt (Fintype.card ι) * D := by
  have hSum : (∑ i, u i ^ 2) ≤ (Fintype.card ι : ℝ) * D ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, D ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (Real.sqrt_le_sqrt hSum).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hD])

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem lollipopRowGronwallFactor_le_of_mem_Icc (S : YMHSetting n 𝔤 V)
    {U τ : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 U) B)
    (hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 U ≠ ⊤) (hτ : τ ∈ Icc 0 U) :
    lollipopRowGronwallFactor S B τ ≤ lollipopRowGronwallFactor S B U := by
  have hInt := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top
    S (hτ.1.trans hτ.2) le_rfl hB (fun _ _ => rfl) hH
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
    ?_ hInt) (mul_nonneg zero_le_two (norm_nonneg _))
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ =>
    Real.iSup_nonneg fun _ => norm_nonneg _

omit [FiniteDimensional ℝ 𝔤] in
private theorem norm_cylindricalIntervalClosure_le_of_eLpNorm
    (F : cylindricalIntervalClosure (OneFormVal 𝔤)) {D : ℝ}
    (h : eLpNorm (F : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) 2 volume ≤
      ENNReal.ofReal D) (hD : 0 ≤ D) : ‖F‖ ≤ D := by
  change ‖(F : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2)))‖ ≤ D
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hD h

/-- On `R ≤ s ≤ 2R` and `0 ≤ t ≤ T`, the actual covariant rows with terminal
time `s + t` have a common family of closure representatives. The point
bound is logarithmic in `R⁻¹`, and the fixed-terminal increment has the
square-root window factor of TeX L11643–11658. -/
theorem exists_covariantLollipop_rows_and_trace_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {U T R : ℝ}
      (_hR : 0 < R) (_hT : 0 ≤ T) (_hS : T + 2 * R ≤ U) (_hU : U ≤ 2)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (_hB : IsYMFlowOn S (Ioc 0 U) B)
      (_hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 U ≠ ⊤)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
      let M := lollipopRowGronwallFactor S B U
      let K := Real.sqrt (Module.finrank ℝ (OneFormVal 𝔤)) * M * Real.sqrt C
      ∃ F : Q → Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ a x j,
          (F a x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn (fun u y => q u y (a.1.1 + a.1.2) x) j 0 a.1.2) ∧
        (∀ a x, Real.sqrt (∑ j, ‖F a x j‖ ^ 2) ≤ K * Real.sqrt (Real.log (2 / R))) ∧
        ∀ a b : Q, a.1.1 + a.1.2 = b.1.1 + b.1.2 → ∀ x,
          Real.sqrt (∑ j, ‖F a x j - F b x j‖ ^ 2) ≤
            K * Real.sqrt (|a.1.1 - b.1.1| / R) := by
  obtain ⟨C, hC, hRows⟩ := exists_const_memLp_and_eLpNorm_row_curv_bracket_le
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S U T R hR hT hS hU B hB hH q hq Q M K
  let τ (a : Q) := a.1.1 + a.1.2
  have hGap (a : Q) : R ≤ τ a - a.1.2 := by dsimp only [τ]; linarith [a.2.1.1]
  have hBefore (a : Q) : a.1.2 < τ a := by linarith [hGap a]
  have hτU (a : Q) : τ a ≤ U := by dsimp only [τ]; linarith [a.2.1.2, a.2.2.2]
  have hτ₂ (a : Q) : τ a ≤ 2 := (hτU a).trans hU
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hMτ (a : Q) : lollipopRowGronwallFactor S B (τ a) ≤ M :=
    lollipopRowGronwallFactor_le_of_mem_Icc S hB hH ⟨a.2.2.1.trans (hBefore a).le, hτU a⟩
  have hFexists (a : Q) (x : Torus2) (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
      ∃ F : cylindricalIntervalClosure (OneFormVal 𝔤),
        (F : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
          cylindricalKernelRowOn (fun u y => q u y (τ a) x) j 0 a.1.2 := by
    rcases a.2.2.1.eq_or_lt with h | h
    · refine ⟨0, ?_⟩
      rw [← h, cylindricalKernelRowOn, Ioc_self, preimage_empty, indicator_empty]
      exact Lp.coeFn_zero _ _ _
    · exact exists_mem_cylindricalIntervalClosure_row_curv_bracket S hB hH hq le_rfl h
        (hBefore a) (hτU a) (by simpa only [sub_zero] using hτ₂ a) x j
  choose F hF using hFexists
  refine ⟨F, hF, ?_, ?_⟩
  · intro a x
    have hGap₀ := hR.trans_le (hGap a)
    have hLog := Real.log_le_log (div_pos (a.2.2.1.trans_lt (hBefore a)) hGap₀)
      ((div_le_div_of_nonneg_right (hτ₂ a) hGap₀.le).trans
        (div_le_div_of_nonneg_left zero_le_two hR (hGap a)))
    have hh (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
        ‖F a x j‖ ≤ M * Real.sqrt (C * Real.log (2 / R)) := by
      have hrow := (hRows S hB hH hq le_rfl a.2.2.1 (hBefore a) (hτU a)
        (by simpa only [sub_zero] using hτ₂ a) x j).2.1
      apply norm_cylindricalIntervalClosure_le_of_eLpNorm _ _ (by positivity)
      rw [eLpNorm_congr_ae (hF a x j)]
      refine hrow.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [sub_zero]
      exact mul_le_mul (hMτ a) (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLog hC.le))
        (Real.sqrt_nonneg _) hM
    calc
      _ ≤ Real.sqrt (Module.finrank ℝ (OneFormVal 𝔤)) *
          (M * Real.sqrt (C * Real.log (2 / R))) :=
        by simpa only [Fintype.card_fin] using
          sqrt_sum_sq_le_card_mul (fun _ => norm_nonneg _) (by positivity) hh
      _ = _ := by
        rw [Real.sqrt_mul hC.le]
        dsimp only [K]
        ring
  · have hOrdered (a b : Q) (hab : a.1.2 ≤ b.1.2) (hτ : τ a = τ b) (x : Torus2) :
        Real.sqrt (∑ j, ‖F a x j - F b x j‖ ^ 2) ≤
          K * Real.sqrt (|a.1.1 - b.1.1| / R) := by
      have hδ : b.1.2 - a.1.2 = a.1.1 - b.1.1 := by dsimp only [τ] at hτ; linarith
      have hDen : (b.1.2 - a.1.2) / (τ b - b.1.2) ≤ |a.1.1 - b.1.1| / R := by
        rw [← hδ, abs_of_nonneg (sub_nonneg.mpr hab)]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hR (hGap b)
      have hh (j : Fin (Module.finrank ℝ (OneFormVal 𝔤))) :
          ‖F a x j - F b x j‖ ≤ M * Real.sqrt (C * (|a.1.1 - b.1.1| / R)) := by
        have hFa := hF a x j
        rw [hτ] at hFa
        have hrow := (hRows S hB hH hq a.2.2.1 hab (hBefore b) (hτU b)
          (by linarith [a.2.2.1, hτ₂ b]) x j).2.2
        have hd := ae_sub_cylindricalKernelRowOn_of_le (fun u y => q u y (τ b) x) j
          a.2.2.1 hab _ _ (hF b x j) hFa
        rw [norm_sub_rev]
        apply norm_cylindricalIntervalClosure_le_of_eLpNorm _ _ (by positivity)
        rw [Submodule.coe_sub, eLpNorm_congr_ae hd]
        exact hrow.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (hMτ b)
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDen hC.le)) (Real.sqrt_nonneg _) hM))
      calc
        _ ≤ Real.sqrt (Module.finrank ℝ (OneFormVal 𝔤)) *
            (M * Real.sqrt (C * (|a.1.1 - b.1.1| / R))) :=
          by simpa only [Fintype.card_fin] using
            sqrt_sum_sq_le_card_mul (fun _ => norm_nonneg _) (by positivity) hh
        _ = _ := by
          rw [Real.sqrt_mul hC.le]
          dsimp only [K]
          ring
    intro a b hτ x
    rcases le_total a.1.2 b.1.2 with h | h
    · exact hOrdered a b h hτ x
    · simpa only [norm_sub_rev (F b x _) (F a x _), abs_sub_comm b.1.1 a.1.1] using
        hOrdered b a h hτ.symm x

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}

/-- The actual covariant lollipop field, represented on the original Wiener
space, has pointwise Gaussian moments and the moving-window increment at fixed
terminal time. TeX L11605–11619 and L11643–11658, before taking a spatial supremum. -/
theorem exists_covariantLollipop_rows_and_vector_moments :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {U T R : ℝ}
      (_hR : 0 < R) (_hT : 0 ≤ T) (_hS : T + 2 * R ≤ U) (_hU : U ≤ 2)
      {B : ℝ → Torus2 → OneFormVal 𝔤} (_hB : IsYMFlowOn S (Ioc 0 U) B)
      (_hH : twoFormL1LinfNorm (fun r => curvature S (B r)) 0 U ≠ ⊤)
      {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket U B q →
      ∀ (hW : IsCylindricalWiener 𝓕 P W),
      let Q := Icc R (2 * R) ×ˢ Icc (0 : ℝ) T
      let M := lollipopRowGronwallFactor S B U
      let K := Real.sqrt (Module.finrank ℝ (OneFormVal 𝔤)) * M * Real.sqrt C
      ∃ F : Q → Torus2 → Fin (Module.finrank ℝ (OneFormVal 𝔤)) →
          cylindricalIntervalClosure (OneFormVal 𝔤),
        (∀ a x j,
          (F a x j : Lp (OneFormVal 𝔤) 2 (volume : Measure (ℝ × Torus2))) =ᵐ[volume]
            cylindricalKernelRowOn (fun u y => q u y (a.1.1 + a.1.2) x) j 0 a.1.2) ∧
        (∀ a x (p : ℝ), 2 ≤ p →
          eLpNorm (hW.cylindricalVectorIntegral (F a x)) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (Real.sqrt (p + 2) * (K * Real.sqrt (Real.log (2 / R))))) ∧
        ∀ a b : Q, a.1.1 + a.1.2 = b.1.1 + b.1.2 → ∀ x (p : ℝ), 2 ≤ p →
          eLpNorm (fun ω => hW.cylindricalVectorIntegral (F a x) ω -
            hW.cylindricalVectorIntegral (F b x) ω) (ENNReal.ofReal p) P ≤
              ENNReal.ofReal (Real.sqrt (p + 2) * (K * Real.sqrt (|a.1.1 - b.1.1| / R))) := by
  obtain ⟨C, hC, hRows⟩ := exists_covariantLollipop_rows_and_trace_bounds
    (n := n) (𝔤 := 𝔤) (V := V)
  refine ⟨C, hC, ?_⟩
  intro S U T R hR hT hS hU B hB hH q hq hW Q M K
  obtain ⟨F, hF, hPoint, hInc⟩ := hRows S hR hT hS hU hB hH hq
  refine ⟨F, hF, ?_, fun a b he x p hp =>
    hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound _ _ hp (hInc a b he x)⟩
  intro a x p hp
  have hTrace : Real.sqrt (∑ j, ‖F a x j - 0‖ ^ 2) ≤
      K * Real.sqrt (Real.log (2 / R)) := by simpa only [sub_zero] using hPoint a x
  have hBound := hW.eLpNorm_sub_cylindricalVectorIntegral_le_of_rowBound
    (F a x) (fun _ => 0) hp hTrace
  have hEq : (fun ω => hW.cylindricalVectorIntegral (F a x) ω -
      hW.cylindricalVectorIntegral (fun _ => 0) ω) =ᵐ[P] hW.cylindricalVectorIntegral (F a x) := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω
    have hz : hW.cylindricalVectorIntegral (fun _ => 0) ω = 0 := by
      simp only [IsCylindricalWiener.cylindricalVectorIntegral, map_zero, hω, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero]
    rw [hz, sub_zero]
  exact (eLpNorm_congr_ae hEq).ge.trans hBound

end YangMillsGlobal

end
