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

import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Stochastic.RefinedUhL2Forcing

/-!
# Duhamel estimate for L² forcing

Provider for `uh_estimate_lem_v1` in `Yang-Mills_Global.tex` L12522–12527.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Candidate for `le:uh_bound`, `e:uh_estimate_lem` (L12522–12527), §10 default background
(jump allowed, `notation:tstop`), Q4, Q6 (`C` depends on `p`). `u` is `u_h` of `e:uh_equ`
(L12488–12491) in its Duhamel (mild) form for an `L²` forcing `h` on `(a, σ) × 𝕋²` of norm one:
`u(s) = ∫_a^{s∧σ} 𝔮_B(r, ·; s, ·) h(r)`, with `𝔮_B = qm` for `s ≤ σ` and the glued `Q` for
`s > σ`. Then `sup_{s ∈ (a,t]} (s∧σ − a)^{−1/p} ‖u(s)‖_{L^p} ≲ Gr_t(C₀F_B)(1 + 𝓕_{t,0})`.
The integrability of the Duhamel integrands is concluded almost everywhere (in `r`, resp. `x`),
which is all an `L²` forcing allows. Hypothesis H (`‖F_B‖_{L¹L^∞([a,t])} < ∞`) removes only the
case of an infinite curvature norm, where the printed estimate does not supply the asserted
integrability (FINDINGS F-c).
Helper (no jump, Icc background, continuous `h`):
`exists_integral_norm_rpow_duhamel_isCovHeatKernelCurv_shift_le`. Missing: backgrounds singular
at `a` (`Ioc`); the glued kernel (`Q = ∫ q⁺ qm` via uniqueness of the propagation) and the jump
bound `e:jump_heat_kernel_bound`; `L²` density from continuous `h`; the `Gr`/`𝓕` transfer. -/
theorem uh_estimate_lem (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ p : ℝ, 2 ≤ p → ∃ C : ℝ, ∀ {a σ t κ : ℝ}
      {B Bm : ℝ → Torus2 → OneFormVal 𝔤}
      {qm Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {h u : ℝ → Torus2 → OneFormVal 𝔤},
      a < σ → a < t → t ≤ a + 2 →
      IsYMFlowOn S (Ioc a σ) Bm → (∀ r ∈ Ioo a σ, Bm r = B r) →
      IsYMFlowOn S (Icc σ (a + 2)) B →
      twoFormL1LinfNorm (fun r => curvature S (B r)) a t ≠ ⊤ →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      0 < κ → κ < 1 / 2 →
      (∀ s ∈ Ioo a σ, ∀ y v, ∃ u₀ : TestDual (OneFormVal 𝔤),
        IsRepresentedBy u₀ (fun z => qm (s - a) y (σ - a) z v) ∧
        IsCovHeatPropagationCurv S S.bracket κ (a + 2 - σ) (fun τ => B (σ + τ)) u₀
          (fun τ x => Q s y (σ + τ) x v)) →
      AEStronglyMeasurable (fun z : ℝ × Torus2 => h z.1 z.2)
        ((volume.restrict (Ioc a σ)).prod volume) →
      (∫⁻ r in Ioc a σ, ∫⁻ y, ‖h r y‖ₑ ^ 2) = 1 →
      (∀ s ∈ Ioc a t, ∀ x, u s x = ∫ r in a..min s σ, ∫ y,
        (if s ≤ σ then qm (r - a) y (s - a) x else Q r y s x) (h r y)) →
      (∀ s ∈ Ioc a t, ∀ x, ∀ᵐ r ∂(volume.restrict (Ioo a (min s σ))),
          Integrable (fun y => (if s ≤ σ then qm (r - a) y (s - a) x else Q r y s x) (h r y))) ∧
        (∀ s ∈ Ioc a t, ∀ᵐ x, IntervalIntegrable (fun r => ∫ y,
          (if s ≤ σ then qm (r - a) y (s - a) x else Q r y s x) (h r y)) volume a (min s σ)) ∧
        (⨆ s ∈ Ioc a t, ENNReal.ofReal ((min s σ - a) ^ (-(1 / p))) *
            eLpNorm (u s) (ENNReal.ofReal p) volume) ≤
          ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) a t *
            (1 + curvNorm S B (fun r => curvature S (B r)) a t 0) := by
  filter_upwards [eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hC₀
  intro p hp
  obtain ⟨C, _, hbound⟩ := exists_eLpNorm_duhamel_jump_le_of_memLp S p hp
  refine ⟨C, ?_⟩
  intro a σ t κ B Bm qm Q h u haσ _ ht hBm hBmB hB hH hqm hκ hκ₂ hprop hh hmass hu
  obtain ⟨hLp, hnorm⟩ := memLp_and_eLpNorm_two_eq_one_of_iterated_lintegral hh hmass
  have hsteps := hbound haσ ht hBm hBmB hB hH hqm hκ (by linarith) hprop hLp
  refine ⟨fun s hs => (hsteps s hs).1, fun s hs => (hsteps s hs).2.1, iSup₂_le fun s hs => ?_⟩
  rw [show u s = _ from funext (hu s hs)]
  have hstep := (hsteps s hs).2.2
  rw [hnorm, mul_one] at hstep
  exact hstep.trans ((mul_le_mul_of_nonneg_left (gronwallFactor_mono_const hC₀ _ a t) zero_le).trans
    (le_mul_of_one_le_right zero_le le_self_add))

end YangMillsGlobal.Proofs.Section10

end
