/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.HigherBackwardKernelWords
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.MixedKernelExactFactors
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-! # Scalar mixed spatial kernel Gaussian bound

The positive-source scalar estimate in `Yang-Mills_Global.tex` (L4714–4743) follows
by composing the terminal and source spatial words at the midpoint. Their curvature
norms are measured on the terminal window and the source horizon, respectively.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mixedScalarKernel_gaussianExp_le {c₁ c₂ d : ℝ}
    (hc : c₁ ≤ c₂) (hd : 0 ≤ d) (z : ℝ) :
    Real.exp (-(c₂ * z ^ 2 / d)) ≤ Real.exp (-(c₁ * z ^ 2 / d)) :=
  Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg z)) hd))

private theorem exists_mixedScalarKernel_terminal_gaussian
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v))
    {c : ℝ} (hc : c ≤ 1 / 16) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
      {p : OperatorKernel E}, IsYMFlowOn S (Ioc 0 T) B → IsCovHeatKernel act T B p →
      0 < s → s < t → t ≤ T → t - s ≤ 1 →
      ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
        ‖mixedKernelRow act B p T (w.map some) [] 0 s y t x‖ₑ ≤
          ENNReal.ofReal C * (1 + curvNorm S B (fun r => curvature S (B r)) s t (k - 1) ^ k) *
            ENNReal.ofReal ((t - s) ^ (-((k : ℝ) + 2) / 2) *
              Real.exp (-(c * dist x y ^ 2 / (t - s)))) := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨C, hC, hFlat⟩ := exists_torusHeatKernel_le_gaussian_of_le_one
    refine ⟨C, hC, ?_⟩
    intro T s t B p hB hp hs hst ht hlag y x w hw
    have hw' := List.length_eq_zero_iff.mp hw
    subst w
    have hDom := norm_isCovHeatKernel_le_torusHeatKernel_of_skew act hSkew hp hs hst ht
      (fun r hr => (contDiff_torusLift_slice hB.1 ⟨hs.trans hr.1, hr.2.le.trans ht⟩).of_le
        (by simp)) y x
    have hd := sub_pos.mpr hst
    have hFlat' := hFlat hd hlag (x - y)
    rw [← dist_eq_norm] at hFlat'
    have hExp : Real.exp (-dist x y ^ 2 / (8 * (t - s))) ≤
        Real.exp (-(c * dist x y ^ 2 / (t - s))) := by
      rw [show -dist x y ^ 2 / (8 * (t - s)) = -((1 / 8 : ℝ) * dist x y ^ 2 / (t - s)) by
        field_simp]
      exact mixedScalarKernel_gaussianExp_le (hc.trans (by norm_num)) hd.le _
    change ‖p s y t x‖ₑ ≤ _
    simp only [Nat.cast_zero, zero_add, show (-(2 : ℝ) / 2) = -1 by norm_num,
      Real.rpow_neg_one, pow_zero]
    calc
      _ ≤ ENNReal.ofReal (C * Real.exp (-dist x y ^ 2 / (8 * (t - s))) / (t - s)) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hDom.trans hFlat')
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((t - s)⁻¹ *
          Real.exp (-(c * dist x y ^ 2 / (t - s)))) := by
        rw [← ENNReal.ofReal_mul hC.le, div_eq_mul_inv, mul_right_comm, ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp
          (mul_nonneg hC.le (inv_nonneg.mpr hd.le)))
      _ ≤ _ := mul_le_mul' (le_mul_of_one_le_right' (by norm_num)) le_rfl
  · obtain ⟨C, hC, hTerminal⟩ :=
      exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian S act k
    refine ⟨C, hC, ?_⟩
    intro T s t B p hB hp hs hst ht hlag y x w hw
    rw [mixedKernelRow_terminal_map_some_eq, ← ofReal_norm]
    refine (hTerminal hLie hSkew hB hp hs hst ht hlag y x w hw).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have hd := sub_pos.mpr hst
    have hPow : (Real.sqrt (t - s) ^ (k + 2))⁻¹ =
        (t - s) ^ (-((k : ℝ) + 2) / 2) := by
      rw [← inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_neg hd.le, ← Real.rpow_mul_natCast hd.le]
      congr 1
      push_cast
      ring
    rw [div_eq_mul_inv, hPow, mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hd.le _)
    rw [show -(dist x y) ^ 2 / (16 * (t - s)) =
      -((1 / 16 : ℝ) * dist x y ^ 2 / (t - s)) by field_simp]
    exact mixedScalarKernel_gaussianExp_le hc hd.le _

/-- Internal (M4). TeX L4734–4738 (the `fp_B` line of `prop:qB-mixed-derivatives-ptwise-bounds`),
positive source. Its conclusion is the first conjunct of anchor 5. -/
theorem mixed_spatial_kernel_gaussian_scalar_posSource_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B → 0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (u w : List (Fin 2)), u.length = m → w.length = k →
          let F := fun r => curvature S (B r)
          let a := 1 + curvNorm S B F 0 t m ^ m
          let b := 1 + curvNorm S B F s t k ^ k
          let g := ENNReal.ofReal ((min s (t - s)) ^ (-(m : ℝ) / 2) *
            (t - s) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-c * (dist x y) ^ 2 / (t - s)))
          ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
            ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ E E E).flip.toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                  (act.comp (-LinearMap.id)))) B T
              (fun s' y' => spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ E E E).toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp act)) B T
                (p s' y') (w.map some) t x)
              (u.map some) s y‖ ≤
                ENNReal.ofReal C * a * b * g := by
  obtain ⟨cSource, hcSource, hSource⟩ :=
    exists_isCovHeatKernel_sourceWord_gaussian_noGronwall S act hLie hSkew
  let c := min (1 / 16 : ℝ) cSource
  have hc : 0 < c := lt_min (by norm_num) hcSource
  refine ⟨c / 2, by positivity, ?_⟩
  intro m k
  obtain ⟨C₁, hC₁, hTerminalBound⟩ :=
    exists_mixedScalarKernel_terminal_gaussian S act hLie hSkew (min_le_left _ _) k
  obtain ⟨C₂, hC₂, hSourceBound⟩ := hSource m
  obtain ⟨D, hD, hCombine⟩ := norm_mixedKernelRow_le_of_midpoint_factors act hc k m
  let C₃ := C₂ * (2 : ℝ) ^ m
  have hC₃ : 0 < C₃ := by dsimp only [C₃]; positivity
  refine ⟨D * C₁ * C₃, by positivity, ?_⟩
  intro T s t B hB hs hst ht hlag y x u w hu hw
  dsimp only
  intro p hp
  let r := (s + t) / 2
  let F := fun v => curvature S (B v)
  let sourceLoss := 1 + curvNorm S B F 0 t m ^ m
  let terminalLoss := 1 + curvNorm S B F s t k ^ k
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hrT : r ≤ T := hrt.le.trans ht
  have hFirstLag : r - s ≤ 1 := by linarith
  have hSecondLag : t - r ≤ 1 := by linarith
  have hTerminal (z : Torus2) :
      ‖mixedKernelRow act B p T (w.map some) [] 0 r z t x‖ₑ ≤
        (ENNReal.ofReal C₁ * terminalLoss) *
          ENNReal.ofReal ((t - r) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-(c * dist x z ^ 2 / (t - r)))) := by
    have hCurv : curvNorm S B F r t (k - 1) ≤ curvNorm S B F s t k :=
      (curvNorm_mono_k S B F r t (Nat.sub_le k 1)).trans
        (curvNorm_mono_interval S B F hsr.le le_rfl k)
    exact (hTerminalBound hB hp (hs.trans hsr) hrt ht hSecondLag z x w hw).trans
      (mul_le_mul' (mul_le_mul' le_rfl (add_le_add_right (pow_le_pow_left' hCurv k) 1)) le_rfl)
  -- The source word uses the kernel and flow on the shortened horizon.
  have hSub : Ioc 0 r ⊆ Ioc 0 T := Ioc_subset_Ioc_right hrT
  have hShortFlow : IsYMFlowOn S (Ioc 0 r) B :=
    ⟨hB.1.mono (prod_mono hSub Subset.rfl),
      fun v hv z => hB.2 v (interior_mono hSub hv) z⟩
  have hShortKernel : IsCovHeatKernel act r B p :=
    IsFundamentalSolOn.mono_horizon hrT hp
  have hSourceCurv : (1 + curvNorm S B F 0 r m) ^ m ≤ (2 : ℝ≥0∞) ^ m * sourceLoss :=
    (pow_le_pow_left' (add_le_add_right (curvNorm_mono_interval S B F le_rfl hrt.le m) 1) m).trans
      (ennreal_one_add_pow_le _ m)
  have hSourceRow (z : Torus2) :
      ‖mixedKernelRow act B p T [] u 0 s y r z‖ₑ ≤
        (ENNReal.ofReal C₃ * sourceLoss) *
          ENNReal.ofReal ((min s (r - s)) ^ (-(m : ℝ) / 2) * (r - s)⁻¹ *
            Real.exp (-(c * dist z y ^ 2 / (r - s)))) := by
    have hHorizon : mixedKernelRow act B p T [] u 0 s y r z =
        mixedKernelRow act B p r [] u 0 s y r z :=
      mixedKernelRow_spatial_horizon_eq act B p T r s r [] u y z
    rw [hHorizon]
    refine (hSourceBound hShortFlow hShortKernel hs hsr le_rfl hFirstLag u hu y z).trans ?_
    have hExp := mixedScalarKernel_gaussianExp_le (min_le_right (1 / 16) cSource)
      (sub_nonneg.mpr hsr.le) (dist z y)
    have hScale : 0 ≤ (min s (r - s)) ^ (-(m : ℝ) / 2) * (r - s)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (le_min hs.le (sub_nonneg.mpr hsr.le)) _)
        (inv_nonneg.mpr (sub_nonneg.mpr hsr.le))
    have hFactor : ENNReal.ofReal C₂ * (1 + curvNorm S B F 0 r m) ^ m ≤
        ENNReal.ofReal C₃ * sourceLoss := by
      calc
        _ ≤ ENNReal.ofReal C₂ * ((2 : ℝ≥0∞) ^ m * sourceLoss) :=
          mul_le_mul' le_rfl hSourceCurv
        _ = _ := by
          simp only [C₃, ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat, mul_assoc]
    exact mul_le_mul' hFactor
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp hScale))
  have hComp {a b v : ℝ} (ha : 0 < a) (hab : a < b) (hbv : b < v) (hv : v ≤ T)
      (x' y' : Torus2) : p a y' v x' = ∫ z, (p b z v x').comp (p a y' b z) :=
    isCovHeatKernel_comp act hSkew hp ha hab hbv hv
      (hB.1.mono (prod_mono (fun _ hz => ⟨(ha.trans hab).trans_le hz.1, hz.2⟩) Subset.rfl))
      y' x'
  have hMixed := hCombine hB.1 hp.1 hComp hs hst ht hlag w u hw hu y x
    (ENNReal.ofReal C₁ * terminalLoss) (ENNReal.ofReal C₃ * sourceLoss) hTerminal hSourceRow
  let g := ENNReal.ofReal ((min s (t - s)) ^ (-(m : ℝ) / 2) *
    (t - s) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-(c / 2 * dist x y ^ 2 / (t - s))))
  have hBound : ‖mixedKernelRow act B p T (w.map some) u 0 s y t x‖ₑ ≤
      ENNReal.ofReal (D * C₁ * C₃) * sourceLoss * terminalLoss * g := by
    calc
      _ ≤ ENNReal.ofReal D * (ENNReal.ofReal C₁ * terminalLoss) *
          (ENNReal.ofReal C₃ * sourceLoss) * g := hMixed
      _ = _ := by
        rw [ENNReal.ofReal_mul (mul_nonneg hD.le hC₁.le), ENNReal.ofReal_mul hD.le]
        ac_rfl
  change ENNReal.ofReal ‖mixedKernelRow act B p T (w.map some) u 0 s y t x‖ ≤ _
  simpa only [ofReal_norm, g, neg_mul, neg_div] using hBound

end YangMillsGlobal.Proofs

end
