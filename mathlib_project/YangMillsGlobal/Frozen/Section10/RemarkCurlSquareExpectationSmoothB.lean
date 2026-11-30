/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `remark_curl_square_expectation_smoothB_v1` (see frozen-anchors.json). Do not edit.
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
import YangMillsGlobal.Proofs.Section10.RemarkCurlSquareExpectationSmoothB

/-!
# Section 10 statement (remark:curl_square_expectation_smoothB#energy)

Source: `Yang-Mills_Global.tex` L12462–12468.
Approval: `formalization/RULINGS.md#A-018`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal

namespace Section10Draft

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
        ∫ x, twoFormNorm (curvature S (B t) x) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section10.remark_curl_square_expectation_smoothB S haσ hσt hta hBm
      hBmB hB hp₀
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section10Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
