/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Local.OneFormAct
public import YangMillsGlobal.Frozen.Local.SpaceTimeDerivativeWord
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.Heat.MixedKernelExactFactors

/-!
# Terminal Gaussian bounds for the curvature kernel

Prove the positive-source bound for spatial covariant derivative words of the curvature
kernel 𝔮_B in `Yang-Mills_Global.tex` (L4350–4354), with the shift of base point at
L4333–4335. The curvature norm and the Gronwall factor use the interval `[s, t]`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology Interval

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (terminal word). The covariant derivative of the terminal kernel column equals
the spatial word with the inline terminal action. -/
theorem covariantDerivativeKernelWord_eq_spaceTimeDerivativeWord_inline
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (B : ℝ → Torus2 → OneFormVal 𝔤) (T t : ℝ) (K : ℝ → Torus2 → E →L[ℝ] E) :
    ∀ w : List (Fin 2), covariantDerivativeKernelWord act (B t) (K t) w =
      spaceTimeDerivativeWord
        (((ContinuousLinearMap.coeLM ℝ).comp
          (ContinuousLinearMap.compL ℝ E E E).toLinearMap).comp
          ((LinearMap.toContinuousLinearMap).toLinearMap.comp act)) B T K (w.map some) t
  | [] => rfl
  | i :: w => by
      funext x
      simp only [covariantDerivativeKernelWord, covDTerminalKernel, kernelConnection,
        List.map_cons, spaceTimeDerivativeWord, covD,
        covariantDerivativeKernelWord_eq_spaceTimeDerivativeWord_inline act B T t K w]
      rfl

/-- Internal (A2). TeX L4333–4335 and L4350–4354. Same type as the frozen anchor. -/
theorem curved_kernel_terminal_gaussian_posSource_internal
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∀ᶠ C₀ : ℝ in atTop, 0 ≤ C₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal E →L[ℝ] OneFormVal E},
          IsCovHeatKernelCurv S act T B q →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
          let F := fun r => curvature S (B r)
          let M := curvNorm S B F s t k
          let W := ENNReal.ofReal C * gronwallFactor C₀ F s t
          let g := ENNReal.ofReal ((t - s) ^ (-((k : ℝ) + 2) / 2) *
            Real.exp (-c * (dist x y) ^ 2 / (t - s)))
          ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ (OneFormVal E) (OneFormVal E)
                  (OneFormVal E)).toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp (oneFormAct act))) B T
              (q s y) (w.map some) t x‖ ≤
            W * (1 + M ^ k) * g := by
  filter_upwards [exists_isCovHeatKernelCurv_terminalWord_gaussian_local S act hLie hSkew]
    with C₀ h
  obtain ⟨hC₀, c, hc, h⟩ := h
  refine ⟨hC₀, c, hc, fun k => ?_⟩
  obtain ⟨C, hC, hBound⟩ := h k
  refine ⟨C * (2 : ℝ) ^ k, mul_pos hC (pow_pos zero_lt_two k), ?_⟩
  intro T s t B hB q hq hs hst ht hlag y x w hw F M W g
  have hWord := hBound hB hq hs hst ht hlag w hw y x
  rw [covariantDerivativeKernelWord_eq_spaceTimeDerivativeWord_inline
    (oneFormAct act) B T t (q s y) w] at hWord
  dsimp only [W]
  calc
    _ ≤ ENNReal.ofReal C * gronwallFactor C₀ F s t * (1 + M) ^ k * g := by
      simpa only [g, neg_div, neg_mul] using hWord
    _ ≤ ENNReal.ofReal C * gronwallFactor C₀ F s t * (2 ^ k * (1 + M ^ k)) * g :=
      mul_le_mul' (mul_le_mul' le_rfl (ennreal_one_add_pow_le M k)) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      ac_rfl

end YangMillsGlobal.Proofs

end
