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
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.FlatCovHeatKernel
import YangMillsGlobal.Stochastic.RefinedUhSingularStart

/-!
# First weighted derivative estimate for the Duhamel field

Provider for `uh_derivative_estimate1_v1` in `Yang-Mills_Global.tex` L12528–12534.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Candidate for `le:uh_bound`, `e:uh_derivative_estimate1` (L12528–12534). Only `(a, σ)` enters,
where `B = Bm`, so only `Bm` is assumed. Here `h` is smooth on `[a, σ] × 𝕋²`. For `L²`
forcing the derivative is weak. Smooth forcing suffices for the dual characterization at
L12484–12486 by density. For `t ∈ (σ, a + 2]`, `x ∈ 𝕋²`,
`α ∈ (0, 1)`, `β > 0`, `λ ∈ (0, 1/2]` (`C` depending on `α, β, λ`):
`∫_a^σ (s − a)^{−α} (t − s)^β ‖𝔭(s, ·; t, x)^{1/2} ∇_B u_h‖²_{L²_y} ds ≲
Gr_σ(2C₀F_B)(1 + 𝓕_{σ,0})² ∫_a^σ (s − a)^{−α+λ} (t − s)^{β−λ} (‖F_B(s)‖_∞ +
(t − s)^{−1/2} ‖h(s)‖_{L²}) ds`. Smooth forcing is a FINDINGS deviation (F-d).
Helper (no jump, `Icc a (a + 2)` background, smooth `h`):
`exists_integral_weighted_covGradient_duhamel_shift_le`. Missing: backgrounds singular at `a`
(`Ioc`; truncate at `a + ε`, monotone limits); the `Gr`/`𝓕` transfer; `p₀` ↔ `torusHeatKernel`. -/
theorem uh_derivative_estimate1 (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ in atTop, ∀ α β l : ℝ, 0 < α → α < 1 → 0 < β → 0 < l → l ≤ 1 / 2 →
      ∃ C : ℝ, ∀ {a σ t : ℝ} {Bm : ℝ → Torus2 → OneFormVal 𝔤}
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
      (∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ (-α) * (t - s) ^ β) *
          ∫⁻ y, ENNReal.ofReal (p₀ (s - a) y (t - a) x 1) * ∑ i : Fin 2, ∑ j : Fin 2,
            ‖covD S.bracket (Bm s) j (fun z => u s z i) y‖ₑ ^ 2) ≤
        ENNReal.ofReal C * gronwallFactor (2 * C₀) (fun r => curvature S (Bm r)) a σ *
          (1 + curvNorm S Bm (fun r => curvature S (Bm r)) a σ 0) ^ 2 *
          ∫⁻ s in Ioc a σ, ENNReal.ofReal ((s - a) ^ (-α + l) * (t - s) ^ (β - l)) *
            ((⨆ y : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (Bm s) y))) +
              ENNReal.ofReal ((t - s) ^ (-(1 / 2) : ℝ)) *
                (∫⁻ y, ‖h s y‖ₑ ^ 2) ^ (1 / 2 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hC₀
  intro α β l hα₀ hα₁ hβ hl₀ hl
  obtain ⟨C, hC, hBound⟩ := exists_integral_weighted_covGradient_duhamel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V) hα₀ hα₁ hβ hl₀ hl
  let k := max 1 ‖S.bracket.toContinuousBilinearMap‖
  have hk : 1 ≤ k := le_max_left _ _
  have hkPos : 0 < k := zero_lt_one.trans_le hk
  have hkₑ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal k := by
    simpa using ENNReal.ofReal_le_ofReal hk
  refine ⟨C * k, ?_⟩
  intro a σ t Bm qm p₀ h u x haσ hσt ht hBm hqm hp₀ hh hH hu
  rw [flat_weighted_lintegral_congr hσt ht hp₀ x]
  let F := fun r => curvature S (Bm r)
  let w (s : ℝ) := ENNReal.ofReal ((s - a) ^ (-α + l) * (t - s) ^ (β - l))
  let f (s : ℝ) := ENNReal.ofReal ((t - s) ^ (-(1 / 2) : ℝ)) *
    (∫⁻ y, ‖h s y‖ₑ ^ 2) ^ (1 / 2 : ℝ)
  let M (s : ℝ) := ⨆ y : Torus2, ENNReal.ofReal (twoFormNorm (F s y))
  let J := ∫⁻ s in Ioc a σ, w s * (M s + f s)
  have hFac : (1 : ℝ≥0∞) ≤ (1 + curvNorm S Bm F a σ 0) ^ 2 :=
    one_le_pow₀ (le_self_add)
  change _ ≤ ENNReal.ofReal (C * k) * gronwallFactor (2 * C₀) F a σ *
    (1 + curvNorm S Bm F a σ 0) ^ 2 * J
  by_cases hTop : twoFormL1LinfNorm F a σ = ⊤
  · have hJ : J ≠ 0 :=
      ne_of_gt (pos_of_ne_zero (weighted_forcing_lintegral_ne_zero haσ hσt hh hH
        (e := -α + l) (f := β - l)) |>.trans_le (lintegral_mono fun s =>
          mul_le_mul_right le_add_self _))
    rw [gronwallFactor, hTop, ennrealExpMul_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hC hkPos)).ne',
      ENNReal.top_mul (ne_of_gt (zero_lt_one.trans_le hFac)), ENNReal.top_mul hJ]
    exact le_top
  have hInt := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top
    S haσ.le le_rfl hBm (fun _ _ => rfl) hTop
  have h := hBound S hBm hqm haσ hσt ht hh hInt hu x
  dsimp only at h
  simp only [hH, mul_one, ENNReal.one_rpow] at h
  have hMajor :
      (∫⁻ s in Ioc a σ, w s * (ENNReal.ofReal ‖S.bracket.toContinuousBilinearMap‖ *
        ENNReal.ofReal (⨆ z : Torus2, ‖F s z 0 1‖) + f s)) ≤ ENNReal.ofReal k * J := by
    dsimp only [J]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro s
    dsimp only
    rw [mul_left_comm (ENNReal.ofReal k)]
    refine mul_le_mul_right ?_ _
    rw [mul_add]
    exact add_le_add
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (Bm s)))
      (by simpa only [one_mul] using mul_le_mul_left hkₑ (f s))
  calc
    _ ≤ _ := h
    _ ≤ ENNReal.ofReal C * gronwallFactor (2 * C₀) F a σ * (ENNReal.ofReal k * J) :=
      mul_le_mul' (mul_le_mul_right
        (ofReal_exp_curvature01_sq_le_gronwallFactor S Bm haσ.le hC₀) _) hMajor
    _ = ENNReal.ofReal (C * k) * gronwallFactor (2 * C₀) F a σ * J := by
      rw [ENNReal.ofReal_mul hC.le]
      ac_rfl
    _ ≤ _ := mul_le_mul_left (le_mul_of_one_le_right' hFac) _

end YangMillsGlobal.Proofs.Section10

end
