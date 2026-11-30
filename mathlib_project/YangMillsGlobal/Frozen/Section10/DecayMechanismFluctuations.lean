/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `decay_mechanism_fluctuations_v1` (see frozen-anchors.json). Do not edit.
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
import YangMillsGlobal.Proofs.Section10.DecayMechanismFluctuations

/-!
# Section 10 statement (le:decay_mechanism_fluctuations)

Source: `Yang-Mills_Global.tex` L13185–13224.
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

/-- Candidate for `le:decay_mechanism_fluctuations` (L13185–13224), jump allowed, Q4, Q2 route
(b), W5. `U` any version of `Z = e^{(t−σ)Δ^F_{B(σ+)}} Ψ_B(σ)` (kernel `Q(·, ·; t, x)`), `F` any
essentially bounded `𝔤`-valued function (`MemLp F ⊤`: the printed `‖F‖_{L^∞}` is implicitly
finite, FINDINGS F-c), `X = ⟨F, [Z¹, Z²]⟩_{L²_x}`, Wick product `X − E X`. For `p ≥ 2`:
`‖X − E X‖_{L^p(Ω)} ≤ C p Gr_t(2C₀F_B) (σ − a)^{1/2} ‖F‖_{L^∞}`.
Hypothesis H states that `‖F_B‖_{L¹L^∞([a,t])} < ∞` (FINDINGS F-c).
Helper (no jump, `Icc a (a + 2)` background, Q1 one-sided limit, `∀ x, ‖F x‖ ≤ M`):
`exists_eLpNorm_wick_integral_inner_bracket_shiftField_le`. Missing: backgrounds singular at `a`
(`Ioc`); the glued kernel (`Q = ∫ q⁺ qm`) and the jump bound `e:jump_heat_kernel_bound`; the
`L²`-window version and its Wick bound (`w7j/DraftJ.lean`, still `sorry`:
`IsCylindricalWiener.exists_stronglyMeasurable_jumpField`,
`exists_eLpNorm_wick_integral_inner_bracket_jumpField_le`; stated there for `Bm` on `Icc a σ` and
`Q = ∫ Kp ∘ qm`); the `Gr` transfer (`exp(c‖[·,·]‖∫sup|F₀₁|)` → `gronwallFactor (2 * C₀)`); modifying `F`
on a null set to a pointwise bound `‖F‖_{L^∞}`. -/
theorem decay_mechanism_fluctuations (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ t κ p : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {F : Torus2 → 𝔤} {U : Torus2 × Ω → OneFormVal 𝔤},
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
      MemLp F ⊤ volume →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (fun s y => Q s y t x) r.1 r.2 - U (x, ω)) 2 P)
        (𝓝[>] a ×ˢ 𝓝[<] σ) (𝓝 0)) →
      2 ≤ p →
      (∀ᵐ ω ∂P, Integrable
          (fun x => inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1)))) ∧
        Integrable (fun ω => ∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) P ∧
        eLpNorm (fun ω => (∫ x, inner ℝ (F x) (S.bracket (U (x, ω) 0) (U (x, ω) 1))) -
            ∫ ω', (∫ x, inner ℝ (F x) (S.bracket (U (x, ω') 0) (U (x, ω') 1))) ∂P)
            (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p * (σ - a) ^ (1 / 2 : ℝ)) *
            gronwallFactor (2 * C₀) (fun r => curvature S (B r)) a t *
            eLpNorm F ⊤ volume :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section10.decay_mechanism_fluctuations S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section10Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
