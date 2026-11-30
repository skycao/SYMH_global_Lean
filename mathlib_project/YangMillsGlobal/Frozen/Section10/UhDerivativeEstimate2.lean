/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `uh_derivative_estimate2_v1` (see frozen-anchors.json). Do not edit.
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
import YangMillsGlobal.Proofs.Section10.UhDerivativeEstimate2

/-!
# Section 10 statement (e:uh_derivative_estimate2)

Source: `Yang-Mills_Global.tex` L12535–12540.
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

/-- Candidate for `le:uh_bound`, `e:uh_derivative_estimate2` (L12535–12540), same setting and
smooth-forcing convention as `uh_derivative_estimate1`.
The estimate is
`‖(s − a)^{−1/8} (t − s)^{1/4} 𝔭^{1/2} ∇_B u_h‖²_{L²_{s,y}([a,σ])} ≲
Gr_σ(2C₀F_B)(1 + 𝓕_{σ,0})³ (σ − a)^{1/8} (t − a)^{1/8}`.
Helper (no jump, `Icc a (a + 2)` background, smooth `h`):
`exists_integral_weighted_covGradient_duhamel_shift_le_eighth` (stronger, `L¹L^∞` in place of
`𝓕`). Missing: backgrounds singular at `a` (`Ioc`); the `Gr`/`𝓕` transfer
(`‖F‖_{L¹L^∞} ≤ 𝓕_{σ,0}`); `p₀` ↔ `torusHeatKernel`. -/
theorem uh_derivative_estimate2 (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C : ℝ, ∀ {a σ t : ℝ} {Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {p₀ : ℝ → Torus2 → ℝ → Torus2 → ℝ →L[ℝ] ℝ} {h u : ℝ → Torus2 → OneFormVal 𝔤}
      (x : Torus2),
      a < σ → σ < t → t ≤ a + 2 →
      IsYMFlowOn S (Ioc a σ) Bm →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernel (0 : 𝔤 →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) 2 (fun _ _ => 0) p₀ →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => h z.1 (torusProj z.2))
        (Icc a σ ×ˢ univ) →
      (∫⁻ r in Ioc a σ, ∫⁻ y, ‖h r y‖ₑ ^ 2) = 1 →
      (∀ s ∈ Ioc a σ, ∀ x', u s x' = ∫ r in a..s, ∫ y, qm (r - a) y (s - a) x' (h r y)) →
      (∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ (-(1 / 4) : ℝ) * (t - s) ^ (1 / 2 : ℝ)) *
          ∫⁻ y, ENNReal.ofReal (p₀ (s - a) y (t - a) x 1) * ∑ i : Fin 2, ∑ j : Fin 2,
            ‖covD S.bracket (Bm s) j (fun z => u s z i) y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C * (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ)) *
          gronwallFactor (2 * C₀) (fun r => curvature S (Bm r)) a σ *
          (1 + curvNorm S Bm (fun r => curvature S (Bm r)) a σ 0) ^ 3 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section10.uh_derivative_estimate2 S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section10Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
