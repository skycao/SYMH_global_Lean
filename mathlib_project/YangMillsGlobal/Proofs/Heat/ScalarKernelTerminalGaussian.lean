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
public import YangMillsGlobal.Frozen.Section9.TorusHeatKernel
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.Heat.IteratedCovariantKernelComparison
import YangMillsGlobal.Heat.MixedFirstKernelGradients
import YangMillsGlobal.Heat.CurvatureMidpointRestart
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-!
# Provider for the frozen anchor `scalar_kernel_terminal_gaussian_posSource_v1`

Registered provider of the SEALED anchor `YangMillsGlobal.scalar_kernel_terminal_gaussian_posSource`
(`YangMillsGlobal/Frozen/Heat/ScalarKernelTerminalGaussian.lean`; A-031, R-045). The proof
applies landed internal
lemmas, as checked in the final #101 packet. As for every provider, no module other than the
frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs.Heat

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal. The internal terminal kernel word is the frozen spatial word with the inline A-020
terminal action. -/
private theorem covariantDerivativeKernelWord_eq_spaceTimeDerivativeWord_inline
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

theorem scalar_kernel_terminal_gaussian_posSource
    (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hLie : ∀ X Y u, act (S.bracket X Y) u = act X (act Y u) - act Y (act X u))
    (hSkew : ∀ X u v, inner ℝ (act X u) v = -inner ℝ u (act X v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k →
      ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
        IsYMFlowOn S (Ioc 0 T) B →
        ∀ {p : ℝ → Torus2 → ℝ → Torus2 → E →L[ℝ] E}, IsCovHeatKernel act T B p →
        0 < s → s < t → t ≤ T → t - s ≤ 1 →
        ∀ (y x : Torus2) (w : List (Fin 2)), w.length = k →
          let F := fun r => curvature S (B r)
          ENNReal.ofReal ‖spaceTimeDerivativeWord
              (((ContinuousLinearMap.coeLM ℝ).comp
                (ContinuousLinearMap.compL ℝ E E E).toLinearMap).comp
                ((LinearMap.toContinuousLinearMap).toLinearMap.comp act)) B T
              (p s y) (w.map some) t x‖ ≤
            ENNReal.ofReal C * (1 + curvNorm S B F s t (k - 1) ^ k) *
              ENNReal.ofReal ((t - s) ^ (-((k : ℝ) + 2) / 2) *
                Real.exp (-c * (dist x y) ^ 2 / (t - s))) := by
  refine ⟨1 / 16, by norm_num, fun k _ => ?_⟩
  obtain ⟨C, hC, h⟩ :=
    exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian
      S act k
  refine ⟨C, hC, ?_⟩
  intro T s t B hB p hp hs hst ht hlag y x w hw F
  have hτ : 0 < t - s := sub_pos.mpr hst
  have key := h hLie hSkew hB hp hs hst ht hlag y x w hw
  rw [covariantDerivativeKernelWord_eq_spaceTimeDerivativeWord_inline act B T t (p s y) w] at key
  have e1 : Real.sqrt (t - s) ^ (k + 2) = (t - s) ^ (((k : ℝ) + 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    push_cast
    ring_nf
  have e2 : (t - s) ^ (-((k : ℝ) + 2) / 2) = ((t - s) ^ (((k : ℝ) + 2) / 2))⁻¹ := by
    rw [neg_div, Real.rpow_neg hτ.le]
  have e3 : -(1 / 16 : ℝ) * dist x y ^ 2 / (t - s) = -dist x y ^ 2 / (16 * (t - s)) := by
    field_simp
  have heq : (t - s) ^ (-((k : ℝ) + 2) / 2) * Real.exp (-(1 / 16 : ℝ) * dist x y ^ 2 / (t - s))
      = Real.exp (-dist x y ^ 2 / (16 * (t - s))) / Real.sqrt (t - s) ^ (k + 2) := by
    rw [e1, e2, e3, mul_comm, ← div_eq_mul_inv]
  rw [heq]
  exact key

end YangMillsGlobal.Proofs.Heat

end
