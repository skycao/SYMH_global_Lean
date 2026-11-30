/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn

import YangMillsGlobal.Heat.BackwardWordEnergy
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvedKernelTerminalGaussianInternal
import YangMillsGlobal.Heat.KernelComposition
import YangMillsGlobal.Heat.MixedKernelExactFactors
import YangMillsGlobal.Heat.MixedSpatialKernelScalarInternal
import YangMillsGlobal.YMFlow.RoughBackgroundScalarDuhamel

/-!
# Mixed spatial kernel Gaussian bounds

The positive-source estimates in `Yang-Mills_Global.tex` (L4734–4743, L4859–4928)
follow by composing the terminal and source words at the midpoint. For the curvature
kernel, the Gronwall factors on the two halves combine over the full interval.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mixedSpatialKernel_gaussian_mono_rate {a c c' d z : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hc : c ≤ c') :
    ENNReal.ofReal (a * Real.exp (-(c' * z ^ 2 / d))) ≤
      ENNReal.ofReal (a * Real.exp (-(c * z ^ 2 / d))) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (sq_nonneg z)) hd))) ha)

/-- Internal (M5a). TeX L4734–4743 (the `fq_B` line), positive source. Its conclusion is the second
conjunct of anchor 5. -/
theorem mixed_spatial_kernel_gaussian_curved_posSource_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ m k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B → 0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (u w : List (Fin 2)), u.length = m → w.length = k →
          let F := fun r => curvature S (B r)
          let a := 1 + curvNorm S B F 0 t m ^ m
          let b := 1 + curvNorm S B F s t k ^ k
          let g := ENNReal.ofReal ((min s (t - s)) ^ (-(m : ℝ) / 2) *
            (t - s) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-c * (dist x y) ^ 2 / (t - s)))
          ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
            IsCovHeatKernelCurv S act T B q →
            ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                  (OneFormVal E)).flip.toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                  ((oneFormAct act).comp (-LinearMap.id)))) B T
              (fun s' y' => spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                    (OneFormVal E)).toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp (oneFormAct act))) B T
                (q s' y') (w.map some) t x)
              (u.map some) s y‖ ≤
                ENNReal.ofReal C * gronwallFactor C₀ F s t * a * b * g := by
  filter_upwards [curved_kernel_terminal_gaussian_posSource_internal S act hLie hSkew,
    exists_isCovHeatKernelCurv_sourceWord_gaussian_of_act S act hLie hSkew]
    with C₀ hTerminal hSource
  obtain ⟨hC₀, c₁, hc₁, hTerminal⟩ := hTerminal
  obtain ⟨_, c₂, hc₂, hSource⟩ := hSource
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨hC₀, c / 2, by positivity, fun m k => ?_⟩
  obtain ⟨C₁, hC₁, hTerminalBound⟩ := hTerminal k
  obtain ⟨C₂, hC₂, hSourceBound⟩ := hSource m
  obtain ⟨D, hD, hCombine⟩ := norm_mixedKernelRow_le_of_midpoint_factors (oneFormAct act) hc k m
  let C₃ := C₂ * (2 : ℝ) ^ m
  have hC₃ : 0 < C₃ := mul_pos hC₂ (pow_pos zero_lt_two m)
  refine ⟨D * C₁ * C₃, by positivity, ?_⟩
  intro T s t B hB hs hst ht hlag y x u w hu hw F a b g q hq
  let r := (s + t) / 2
  have hsr : s < r := by dsimp only [r]; linarith
  have hrt : r < t := by dsimp only [r]; linarith
  have hrT : r ≤ T := hrt.le.trans ht
  have hFirstLag : r - s ≤ 1 := by linarith
  have hSecondLag : t - r ≤ 1 := by linarith
  let Φ₁ := ENNReal.ofReal C₁ * gronwallFactor C₀ F r t * b
  let Φ₂ := ENNReal.ofReal C₃ * gronwallFactor C₀ F s r * a
  have hTerminalRow (z : Torus2) :
      ‖mixedKernelRow (oneFormAct act) B q T (w.map some) [] 0 r z t x‖ₑ ≤
        Φ₁ * ENNReal.ofReal ((t - r) ^ (-((k : ℝ) + 2) / 2) *
          Real.exp (-(c * dist x z ^ 2 / (t - r)))) := by
    have hRow := hTerminalBound hB hq (hs.trans hsr) hrt ht hSecondLag z x w hw
    rw [mixedKernelRow_terminal_map_some_eq, ← ofReal_norm,
      covariantDerivativeKernelWord_eq_spaceTimeDerivativeWord_inline
        (oneFormAct act) B T t (q r z) w]
    have hCurv := curvNorm_mono_interval S B F hsr.le (le_refl t) k
    have hFactor : ENNReal.ofReal C₁ * gronwallFactor C₀ F r t *
        (1 + curvNorm S B F r t k ^ k) ≤ Φ₁ :=
      mul_le_mul' le_rfl (add_le_add_right (pow_le_pow_left' hCurv k) 1)
    have hGaussian := mixedSpatialKernel_gaussian_mono_rate (z := dist x z)
      (Real.rpow_nonneg (sub_nonneg.mpr hrt.le) (-((k : ℝ) + 2) / 2))
      (sub_nonneg.mpr hrt.le) (min_le_left c₁ c₂)
    apply hRow.trans
    simpa only [neg_mul, neg_div] using mul_le_mul' hFactor hGaussian
  have hSub : Ioc 0 r ⊆ Ioc 0 T := Ioc_subset_Ioc_right hrT
  have hShortFlow : IsYMFlowOn S (Ioc 0 r) B :=
    ⟨hB.1.mono (prod_mono hSub Subset.rfl),
      fun v hv z => hB.2 v (interior_mono hSub hv) z⟩
  have hShortKernel : IsCovHeatKernelCurv S act r B q :=
    IsCovHeatKernelCurv.mono_horizon S act hrT hq
  have hSourceCurv : (1 + curvNorm S B F 0 r m) ^ m ≤ (2 : ℝ≥0∞) ^ m * a :=
    (pow_le_pow_left' (add_le_add_right (curvNorm_mono_interval S B F le_rfl hrt.le m) 1) m).trans
      (ennreal_one_add_pow_le _ m)
  have hSourceFactor : ENNReal.ofReal C₂ * gronwallFactor C₀ F s r *
      (1 + curvNorm S B F 0 r m) ^ m ≤ Φ₂ := calc
    _ ≤ ENNReal.ofReal C₂ * gronwallFactor C₀ F s r * (2 ^ m * a) :=
      mul_le_mul' le_rfl hSourceCurv
    _ = Φ₂ := by
      dsimp only [Φ₂, C₃]
      rw [ENNReal.ofReal_mul hC₂.le, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      ac_rfl
  have hSourceRow (z : Torus2) :
      ‖mixedKernelRow (oneFormAct act) B q T [] u 0 s y r z‖ₑ ≤
        Φ₂ * ENNReal.ofReal ((min s (r - s)) ^ (-(m : ℝ) / 2) * (r - s)⁻¹ *
          Real.exp (-(c * dist z y ^ 2 / (r - s)))) := by
    have hHorizon : mixedKernelRow (oneFormAct act) B q T [] u 0 s y r z =
        mixedKernelRow (oneFormAct act) B q r [] u 0 s y r z :=
      mixedKernelRow_spatial_horizon_eq (oneFormAct act) B q T r s r [] u y z
    rw [hHorizon]
    have hRow := hSourceBound hShortFlow hShortKernel hs hsr le_rfl hFirstLag u hu y z
    simp only [mixedLagGaussianBound, zero_max, zero_add, Nat.cast_zero,
      show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hRow
    have hd := sub_nonneg.mpr hsr.le
    have hScale : 0 ≤ (min s (r - s)) ^ (-(m : ℝ) / 2) * (r - s)⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (le_min hs.le hd) _) (inv_nonneg.mpr hd)
    exact hRow.trans (mul_le_mul' hSourceFactor
      (mixedSpatialKernel_gaussian_mono_rate hScale hd (min_le_right c₁ c₂)))
  have hComp {α β γ : ℝ} (hα : 0 < α) (hαβ : α < β) (hβγ : β < γ) (hγ : γ ≤ T)
      (x' y' : Torus2) : q α y' γ x' = ∫ z, (q β z γ x').comp (q α y' β z) :=
    isCovHeatKernelCurv_comp S act hSkew hq hα hαβ hβγ hγ
      (hB.1.mono (prod_mono (fun _ hz => ⟨(hα.trans hαβ).trans_le hz.1, hz.2⟩) Subset.rfl))
      y' x'
  have hMixed := hCombine hB.1 hq.1 hComp hs hst ht hlag w u hw hu y x
    Φ₁ Φ₂ hTerminalRow hSourceRow
  have hFactors : ENNReal.ofReal D * Φ₁ * Φ₂ =
      ENNReal.ofReal (D * C₁ * C₃) * gronwallFactor C₀ F s t * a * b := by
    rw [← gronwallFactor_mul_split C₀ F hsr.le hrt.le,
      ENNReal.ofReal_mul (mul_nonneg hD.le hC₁.le), ENNReal.ofReal_mul hD.le]
    dsimp only [Φ₁, Φ₂]
    ac_rfl
  change ENNReal.ofReal ‖mixedKernelRow (oneFormAct act) B q T (w.map some) u 0 s y t x‖ ≤ _
  rw [ofReal_norm]
  rw [hFactors] at hMixed
  simpa only [g, neg_mul, neg_div] using hMixed

/-- Internal (M5b). TeX L4714–4720 and L4734–4743. Same type as the frozen anchor. -/
theorem mixed_spatial_kernel_gaussians_posSource_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ m k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B → 0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (u w : List (Fin 2)), u.length = m → w.length = k →
          let F := fun r => curvature S (B r)
          let a := 1 + curvNorm S B F 0 t m ^ m
          let b := 1 + curvNorm S B F s t k ^ k
          let g := ENNReal.ofReal ((min s (t - s)) ^ (-(m : ℝ) / 2) *
            (t - s) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-c * (dist x y) ^ 2 / (t - s)))
          (∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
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
                ENNReal.ofReal C * a * b * g) ∧
          (∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
            IsCovHeatKernelCurv S act T B q →
            ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                  (OneFormVal E)).flip.toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp
                  ((oneFormAct act).comp (-LinearMap.id)))) B T
              (fun s' y' => spaceTimeDerivativeWord
                (((ContinuousLinearMap.coeLM ℝ).comp
                  (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                    (OneFormVal E)).toLinearMap).comp
                  ((LinearMap.toContinuousLinearMap).toLinearMap.comp (oneFormAct act))) B T
                (q s' y') (w.map some) t x)
              (u.map some) s y‖ ≤
                ENNReal.ofReal C * gronwallFactor C₀ F s t * a * b * g) := by
  obtain ⟨c₁, hc₁, hScalar⟩ :=
    mixed_spatial_kernel_gaussian_scalar_posSource_internal S act hLie hSkew
  filter_upwards [mixed_spatial_kernel_gaussian_curved_posSource_internal S act hLie hSkew]
    with C₀ hCurved
  obtain ⟨hC₀, c₂, hc₂, hCurved⟩ := hCurved
  refine ⟨hC₀, min c₁ c₂, lt_min hc₁ hc₂, fun m k => ?_⟩
  obtain ⟨C₁, hC₁, hScalarBound⟩ := hScalar m k
  obtain ⟨C₂, _, hCurvedBound⟩ := hCurved m k
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro T s t B hB hs hst ht hlag y x u w hu hw F a b g
  have hd := sub_nonneg.mpr hst.le
  have hScale : 0 ≤ (min s (t - s)) ^ (-(m : ℝ) / 2) *
      (t - s) ^ (-((k : ℝ) + 2) / 2) :=
    mul_nonneg (Real.rpow_nonneg (le_min hs.le hd) _) (Real.rpow_nonneg hd _)
  have hGaussian {c : ℝ} (hc : min c₁ c₂ ≤ c) :
      ENNReal.ofReal ((min s (t - s)) ^ (-(m : ℝ) / 2) *
        (t - s) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-c * dist x y ^ 2 / (t - s))) ≤ g := by
    simpa only [g, neg_mul, neg_div] using
      (mixedSpatialKernel_gaussian_mono_rate (z := dist x y) hScale hd hc)
  constructor
  · intro p hp
    exact (hScalarBound hB hs hst ht hlag y x u w hu hw hp).trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_max_left C₁ C₂)) le_rfl) le_rfl)
        (hGaussian (min_le_left c₁ c₂)))
  · intro q hq
    exact (hCurvedBound hB hs hst ht hlag y x u w hu hw hq).trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂)) le_rfl) le_rfl) le_rfl)
        (hGaussian (min_le_right c₁ c₂)))

end YangMillsGlobal.Proofs

end
