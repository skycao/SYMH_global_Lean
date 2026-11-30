/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Process.Filtration
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.Noise.NoiseSpace
public import YangMillsGlobal.Frozen.Noise.IsCylindricalWiener
public import YangMillsGlobal.Frozen.Setting.CovD
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Analysis.IsRepresentedBy
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernel
public import YangMillsGlobal.Frozen.Heat.IsCovHeatKernelCurv
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagation
public import YangMillsGlobal.Frozen.Heat.IsCovHeatPropagationCurv
public import YangMillsGlobal.Frozen.InvNorm.CovDTwoForm
public import YangMillsGlobal.Frozen.SYMHEps.CovCodiff
public import YangMillsGlobal.Frozen.SYMHEps.NoisePathIntegral
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormL1LinfNorm
public import YangMillsGlobal.Frozen.CurvNorm.GronwallFactor
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm

import YangMillsGlobal.Heat.FlatCovHeatKernel
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.Stochastic.RefinedExpectations
import YangMillsGlobal.YMFlow.RoughComparison

/-!
# Provider for the frozen Section 10 anchor `remark_curl_square_expectation_smoothB_v1`

Source: `Yang-Mills_Global.tex` L12462–12468.
Approval: `formalization/RULINGS.md#A-018`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Candidate for `remark:curl_square_expectation_smoothB` (L12462–12468, the displayed identity
L12465–12467), in the printed jump form on the Q4 slab. For `t` with a Yang–Mills flow `Bm` on
`[a, σ]` (`Bm(σ) = B(σ−)`) agreeing with `B` on `[a, σ)`, and `B` a Yang–Mills flow on `[σ, t]`:
`∫_x 2 ‖𝔭^{1/2}(·, ·; t, x) ∇_B F_B‖²_{L²_{s,y}([a, t])} dx
 = ‖F_B(a)‖² − ‖F_B(σ−)‖² + ‖F_B(σ+)‖² − ‖F_B(t)‖²`, with `F_B(a)` read from `Bm` (the flow
started at the slab start, as the printed `F_B(0)`; this also covers `a = σ`). All quantities are
finite (real form). The identity forces the ℓ² reading of `|∇_B F_B|²` (FINDINGS F-a); the
remark is printed in jump form but attached to the smooth lemma (F-e).
Helper: `integral_two_mul_torusHeatKernel_covD_curvature_sq_eq_jump` (`b = t`). Missing:
`p₀` ↔ `torusHeatKernel` (existence and uniqueness of the flat kernel for `act = 0`), and
`twoFormNorm`/`covDTwoForm` ↔ `|F₀₁|`, `‖covD … F₀₁‖`. -/
theorem remark_curl_square_expectation_smoothB (S : YMHSetting n 𝔤 V) {a σ t : ℝ}
    (haσ : a ≤ σ) (hσt : σ ≤ t) (hta : t ≤ a + 2) {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
    (hBm : IsYMFlowOn S (Icc a σ) Bm) (hBmB : ∀ r ∈ Ico a σ, Bm r = B r)
    (hB : IsYMFlowOn S (Icc σ t) B)
    {p₀ : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ}
    (hp₀ : IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p₀) :
    (∫ x, 2 * ∫ s in a..t, ∫ y, p₀ (s - a) y (t - a) x 1 *
        ∑ i : Fin 2, twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) y) ^ 2) =
      (∫ x, twoFormNorm (curvature S (Bm a) x) ^ 2) -
        (∫ x, twoFormNorm (curvature S (Bm σ) x) ^ 2) +
        (∫ x, twoFormNorm (curvature S (B σ) x) ^ 2) -
        ∫ x, twoFormNorm (curvature S (B t) x) ^ 2 := by
  let kernelRow (x : Torus2) (s : ℝ) := ∫ y, p₀ (s - a) y (t - a) x 1 *
    ∑ i : Fin 2, twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) y) ^ 2
  let flatRow (A : ℝ → Torus2 → OneFormVal 𝔤) (x : Torus2) (s : ℝ) :=
    ∫ y, torusHeatKernel (t - s) (x - y) * ‖covDivCurvature S (A s) y‖ ^ 2
  have ht' : t - a ≤ 2 := by linarith only [hta]
  have hrow (x : Torus2) {s : ℝ} (hs : s ∈ Ioo a t) : kernelRow x s = flatRow B x s := by
    have hlag : (t - a) - (s - a) = t - s := by ring
    have hflat (y : Torus2) : p₀ (s - a) y (t - a) x 1 = torusHeatKernel (t - s) (x - y) := by
      simpa only [hlag, mul_one] using isCovHeatKernel_zero_apply_eq_torusHeatKernel_mul hp₀
        (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) ht' y x 1
    simp only [kernelRow, flatRow, hflat, Fin.sum_univ_two,
      twoFormNorm_covDTwoForm_curvature_eq_norm,
      norm_covDivCurvature_sq]
  have hpre (x : Torus2) : kernelRow x =ᵐ[volume.restrict (uIoc a σ)] flatRow Bm x := by
    rw [uIoc_of_le haσ, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [hrow x ⟨hs.1, hs.2.trans_le hσt⟩]
    simp only [flatRow, hBmB s ⟨hs.1.le, hs.2⟩]
  have hpost (x : Torus2) : kernelRow x =ᵐ[volume.restrict (uIoc σ t)] flatRow B x := by
    rw [uIoc_of_le hσt, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hrow x ⟨haσ.trans_lt hs.1, hs.2⟩
  have hm : ∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (flatRow Bm x) volume a σ := by
    simpa only [flatRow, ← norm_covDivCurvature_sq] using
      ae_intervalIntegrable_heat_covD_curvature_sq S haσ hσt hBm
  have hp : ∀ᵐ x ∂(volume : Measure Torus2), IntervalIntegrable (flatRow B x) volume σ t := by
    simpa only [flatRow, ← norm_covDivCurvature_sq] using
      ae_intervalIntegrable_heat_covD_curvature_sq S hσt le_rfl hB
  have hsplit : (fun x => ∫ s in a..t, kernelRow x s) =ᵐ[(volume : Measure Torus2)]
      fun x => (∫ s in a..σ, flatRow Bm x s) + ∫ s in σ..t, flatRow B x s := by
    filter_upwards [hm, hp] with x hmx hpx
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hmx.congr_ae (hpre x).symm) (hpx.congr_ae (hpost x).symm),
      intervalIntegral.integral_congr_ae_restrict (hpre x),
      intervalIntegral.integral_congr_ae_restrict (hpost x)]
  change (∫ x, 2 * ∫ s in a..t, kernelRow x s) = _
  rw [integral_congr_ae (hsplit.mono fun _ hx => congrArg (fun r : ℝ => 2 * r) hx)]
  simpa only [flatRow, twoFormNorm_curvature_eq_norm, norm_covDivCurvature_sq] using
    integral_two_mul_torusHeatKernel_covD_curvature_sq_eq_jump S haσ hσt le_rfl hBm hB

end YangMillsGlobal.Proofs.Section10

end
