/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
-- Frozen anchor `phi_cross_term_estimate_v1` (see frozen-anchors.json). Do not edit.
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
import YangMillsGlobal.Proofs.Section10.PhiCrossTermEstimate

/-!
# Section 10 statement (le:phi_cross_term_estimate)

Source: `Yang-Mills_Global.tex` L13159–13182.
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

/-- Candidate for `le:phi_cross_term_estimate` (L13159–13182), jump allowed, Q4, Q2 route (b),
W5. Higgs objects with the action `ρ_* = (ContinuousLinearMap.coeLM ℝ).comp S.ρStar`: `pm` the
frozen `𝔭` kernel of `Bm(a + ·)`, `Pg` the glued Higgs kernel (frozen `IsCovHeatPropagation`
along `B(σ + ·)` of `pm(s − a, y; σ − a, ·) v`), `U` any version of
`e^{(t−σ)Δ_{B(σ+)}} Φ_lin[B](σ)` (Higgs noise `Wh`), and `φ` the propagation of a smooth `φ̃`
from `σ`, `Φ = φ(t − σ) = e^{(t−σ)Δ_{B(σ+)}} φ̃`. For `p ≥ 2`:
`‖∫_x |Φ|² ⟨Φ, U(x)⟩_V‖_{L^p(Ω)} ≤ C p^{1/2} (σ − a)^{1/2} ‖Φ‖³_{L⁶}`.
No Gronwall factor (diamagnetic inequality), so no `C₀` and no hypothesis H.
Helper (no jump, smooth background on `Icc a (a + 2)`, Q1 one-sided limit, continuous `Φ`):
`IsCylindricalWiener.eLpNorm_integral_norm_sq_mul_inner_isCovHeatKernel_shiftField_le`. Missing:
backgrounds singular at `a` (`Ioc`); the glued Higgs kernel (`Pg = ∫ p⁺ pm` via uniqueness of the
propagation) and its diamagnetic bound across `σ`; the `L²`-window version (generic
`IsCylindricalWiener.exists_stronglyMeasurable_windowField` and
`IsCylindricalWiener.eLpNorm_integral_inner_windowField_le` of `w7j/DraftJ.lean`, still `sorry`;
no Higgs-specific jump-field lemma there yet); continuity of `φ (t − σ)` from the
frozen propagation (classical solution). -/
theorem phi_cross_term_estimate (S : YMHSetting n 𝔤 V) :
    ∃ C : ℝ, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {Wh : Ω → ℝ → TestDual V} {a σ t κ p : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {pm Pg : ℝ → Torus2 → ℝ → Torus2 → V →L[ℝ] V}
      {φ₀ : Torus2 → V} {φ : ℝ → Torus2 → V} {U : Torus2 × Ω → V},
      IsCylindricalWiener 𝓕 P Wh → 0 ≤ a → a < σ → σ < t → t ≤ a + 2 →
      IsYMFlowOn S (Ioc a σ) Bm → (∀ r ∈ Ioo a σ, Bm r = B r) →
      IsYMFlowOn S (Icc σ (a + 2)) B →
      IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (σ - a)
        (fun τ => Bm (a + τ)) pm →
      0 < κ → κ < 1 / 2 →
      (∀ s ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual V,
        IsRepresentedBy u₀ (fun z => pm (s - a) y (σ - a) z v) ∧
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (a + 2 - σ)
          (fun τ => B (σ + τ)) u₀ (fun τ x => Pg s y (σ + τ) x v)) →
      ContDiff ℝ (⊤ : ℕ∞) (φ₀ ∘ torusProj) →
      (∃ u₀ : TestDual V, IsRepresentedBy u₀ φ₀ ∧
        IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ (a + 2 - σ)
          (fun τ => B (σ + τ)) u₀ φ) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun r : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (Wh ω) (fun s y => Pg s y t x) r.1 r.2 - U (x, ω)) 2 P)
        (𝓝[>] a ×ˢ 𝓝[<] σ) (𝓝 0)) →
      2 ≤ p →
      (∀ᵐ ω ∂P, Integrable
          (fun x => ‖φ (t - σ) x‖ ^ 2 * inner ℝ (φ (t - σ) x) (U (x, ω)))) ∧
        eLpNorm (fun ω => ∫ x, ‖φ (t - σ) x‖ ^ 2 * inner ℝ (φ (t - σ) x) (U (x, ω)))
            (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p ^ (1 / 2 : ℝ) * (σ - a) ^ (1 / 2 : ℝ)) *
            eLpNorm (φ (t - σ)) 6 volume ^ 3 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact YangMillsGlobal.Proofs.Section10.phi_cross_term_estimate S
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Section10Draft

end YangMillsGlobal

end
-- FROZEN_ANCHOR_SUFFIX_END
