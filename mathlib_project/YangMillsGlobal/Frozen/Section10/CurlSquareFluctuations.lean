/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `curl_square_fluctuations_v1` (see frozen-anchors.json). Do not edit.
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
import YangMillsGlobal.Proofs.Section10.CurlSquareFluctuations

/-!
# Section 10 statement (le:curl_square_fluctuations)

Source: `Yang-Mills_Global.tex` L13227–13261.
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

/-- Candidate for `le:curl_square_fluctuations` (L13227–13261), jump allowed, Q4, Q2 route (b),
W5. `U` any version of `∇^k_{B(t)} Z(t, ·)` (kernel `∇^k_{B(t)} Q(s, y; t, ·) v (x)`),
`X = ‖∇^k Z‖²_{L²_x}`, Wick product `X − E X`. For `p ≥ 2`:
`‖X − E X‖_{L^p(Ω)} ≤ C p Gr_t(2C₀F_B) (1 + 𝓕_{[σ,t],1})² (σ − a)^{1/2} (t − σ)^{−1}`.
Hypothesis H states that `‖F_B‖_{L¹L^∞([a,t])} < ∞` (FINDINGS F-c).
Helper (no jump, `Icc a (a + 2)` background, Q1 one-sided limit):
`exists_eLpNorm_wick_integral_sq_norm_terminalGradient_shiftField_le`. Missing: backgrounds
singular at `a` (`Ioc`); the glued kernel (`Q = ∫ q⁺ qm`) and the jump bound
`e:jump_heat_kernel_bound_derivatives`; the `L²`-window version and its Wick bound
(`w7j/DraftJ.lean`, still `sorry`: `IsCylindricalWiener.exists_stronglyMeasurable_terminalGradient_jumpField`,
`exists_eLpNorm_wick_integral_sq_norm_terminalGradient_jumpField_le`; `Icc` `Bm`, `Q = ∫ Kp ∘ qm`
there); the `Gr`/`𝓕` transfer (`gronwallFactor (2 * C₀)`, `weightedCurvatureGradient01L1` → `curvNorm … σ t 1`); identification
of the frozen-`covD` kernel `K` with `curvatureTerminalGradientKernel`. -/
theorem curl_square_fluctuations (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ t κ p : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {U : Torus2 × Ω → OneFormVal 𝔤} (k : Fin 2),
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → a < σ → σ < t → t ≤ a + 2 →
      IsYMFlowOn S (Ioc a σ) Bm → (∀ r ∈ Ioo a σ, Bm r = B r) →
      IsYMFlowOn S (Icc σ (a + 2)) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) a t ≠ ⊤ →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      0 < κ → κ < 1 / 2 →
      (∀ s ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual (OneFormVal 𝔤),
        IsRepresentedBy u₀ (fun z => qm (s - a) y (σ - a) z v) ∧
        IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => B (σ + τ)) u₀
          (fun τ x => Q s y (σ + τ) x v)) →
      (∀ x, ∀ s ∈ Ioo a σ, ∀ y v i,
        K x s y v i = covD S.bracket (B t) k (fun x' => Q s y t x' v i) x) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (K x) r.1 r.2 - U (x, ω)) 2 P)
        (𝓝[>] a ×ˢ 𝓝[<] σ) (𝓝 0)) →
      2 ≤ p →
      (∀ᵐ ω ∂P, Integrable (fun x => ‖U (x, ω)‖ ^ 2)) ∧
        Integrable (fun ω => ∫ x, ‖U (x, ω)‖ ^ 2) P ∧
        eLpNorm (fun ω => (∫ x, ‖U (x, ω)‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω')‖ ^ 2) ∂P)
            (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p * (σ - a) ^ (1 / 2 : ℝ) * (t - σ)⁻¹) *
            gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a t *
            (1 + curvNorm S B (fun r => curvature S (B r)) σ t 1) ^ 2 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section10.curl_square_fluctuations S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section10Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
