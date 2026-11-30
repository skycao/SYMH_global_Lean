/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `cross_term_expansion_v1` (see frozen-anchors.json). Do not edit.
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
import YangMillsGlobal.Proofs.Section10.CrossTermExpansion

/-!
# Section 10 statement (le:cross_term_expansion)

Source: `Yang-Mills_Global.tex` L13136–13157.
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

/-- Candidate for `le:cross_term_expansion` (L13136–13157), jump allowed (L13135), Q4, Q2 route
(b), W5. `U` is any version of `∇^k_{B(t)} Z(t, ·)`, `Z = e^{(t−σ)Δ^F_{B(σ+)}} Ψ_B(σ)`, kernel
`K_x(s, y) v = ∇^k_{B(t)} Q(s, y; t, ·) v (x)`. The pairing `⟨F_B(t, x), ∇^k Z(x)⟩_𝔤` is read with
`F_B(t) = F^{12}_B(t)` in slot `j` of the one-form `∇^k Z` (FINDINGS F-b). This includes
the contraction used at L13973, pairing `F^{12}` with `curl = ∇¹Z² − ∇²Z¹`. For `p ≥ 2`:
`‖∫_x ⟨F^{12}_B(t), (∇^k Z)_j⟩‖_{L^p(Ω)} ≤ C p^{1/2} Gr_t(C₀F_B) (σ − a)^{1/2} ‖∇_B F_B(t)‖_{L²}`.
Hypothesis H retains the bound with its integrability conclusions under finite curvature
norm (FINDINGS F-c).
Helper (no jump, `Icc a (a + 2)` background, Q1 one-sided limit):
`IsCylindricalWiener.eLpNorm_integral_inner_terminalGradient_shiftField_le`. Missing: backgrounds
singular at `a` (`Ioc`); the glued kernel (`Q = ∫ q⁺ qm` via uniqueness of the propagation) and
the jump bounds `e:jump_heat_kernel_bound(_derivatives)`; the `L²`-window version and its moment
bound (`w7j/DraftJ.lean`, still `sorry`:
`IsCylindricalWiener.exists_stronglyMeasurable_terminalGradient_jumpField` for existence,
`IsCylindricalWiener.eLpNorm_integral_inner_terminalGradient_jumpField_le`; stated there for `Bm`
on `Icc a σ` and the glued kernel as `∫ Kp ∘ qm`, so the `Ioc` case and the identification with
the propagation form of `Q` remain); the `Gr` transfer
(`exp(c‖[·,·]‖∫sup|F₀₁|)` → `gronwallFactor C₀`); identification of the frozen-`covD` kernel `K`
with `curvatureTerminalGradientKernel`. -/
theorem cross_term_expansion (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ t κ p : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {U : Torus2 × Ω → OneFormVal 𝔤} (k j : Fin 2),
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
      (∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (curvature S (B t) x 0 1) (U (x, ω) j))) ∧
        eLpNorm (fun ω => ∫ x, inner ℝ (curvature S (B t) x 0 1) (U (x, ω) j))
            (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p ^ (1 / 2 : ℝ) * (σ - a) ^ (1 / 2 : ℝ)) *
            gronwallFactor C₀ (fun r => curvature S (B r)) a t *
            (∫⁻ x, ∑ i : Fin 2, ENNReal.ofReal
              (twoFormNorm (covDTwoForm S.bracket (B t) i (curvature S (B t)) x)) ^ 2) ^
              (1 / 2 : ℝ) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section10.cross_term_expansion S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section10Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
