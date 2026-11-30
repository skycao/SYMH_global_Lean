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
# Second weighted derivative estimate for the Duhamel field

Provider for `uh_derivative_estimate2_v1` in `Yang-Mills_Global.tex` L12535–12540.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace YangMillsGlobal.Proofs.Section10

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
          (1 + curvNorm S Bm (fun r => curvature S (Bm r)) a σ 0) ^ 3 := by
  filter_upwards [eventually_ge_atTop (2 * ‖S.bracket.toContinuousBilinearMap‖)] with C₀ hC₀
  obtain ⟨C, hC, hBound⟩ := exists_integral_weighted_covGradient_duhamel_le_eighth_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V)
  let k := max 1 ‖S.bracket.toContinuousBilinearMap‖
  have hk : 1 ≤ k := le_max_left _ _
  have hkPos : 0 < k := zero_lt_one.trans_le hk
  have hkₑ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal k := by
    simpa using ENNReal.ofReal_le_ofReal hk
  refine ⟨C * k, ?_⟩
  intro a σ t Bm qm p₀ h u x haσ hσt ht hBm hqm hp₀ hh hH hu
  rw [flat_weighted_lintegral_congr hσt ht hp₀ x]
  let F := fun r => curvature S (Bm r)
  let R := 1 + curvNorm S Bm F a σ 0
  let L := (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ)
  have hL : 0 < L := mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr haσ) _)
    (Real.rpow_pos_of_pos (sub_pos.mpr (haσ.trans hσt)) _)
  have hR : (1 : ℝ≥0∞) ≤ R := le_self_add
  change _ ≤ ENNReal.ofReal (C * k * ((σ - a) ^ (1 / 8 : ℝ)) *
    ((t - a) ^ (1 / 8 : ℝ))) * gronwallFactor (2 * C₀) F a σ * R ^ 3
  have hPrefactor :
      ENNReal.ofReal (C * k * (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ)) =
        ENNReal.ofReal (C * L) * ENNReal.ofReal k := by
    rw [← ENNReal.ofReal_mul (mul_pos hC hL).le]
    congr 1
    dsimp [L]
    ring
  rw [hPrefactor]
  by_cases hTop : twoFormL1LinfNorm F a σ = ⊤
  · rw [gronwallFactor, hTop, ennrealExpMul_top,
      ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos hC hL)).ne'
        (ENNReal.ofReal_pos.mpr hkPos).ne'),
      ENNReal.top_mul (ne_of_gt (zero_lt_one.trans_le (one_le_pow₀ hR)))]
    exact le_top
  have hInt := intervalIntegrable_iSup_curvature01_of_twoFormL1LinfNorm_ne_top
    S haσ.le le_rfl hBm (fun _ _ => rfl) hTop
  have h := hBound S hBm hqm haσ hσt ht hh hInt hu x
  simp only [hH, mul_one] at h
  have hI : ENNReal.ofReal (∫ r in a..σ, ⨆ z : Torus2, ‖F r z 0 1‖) ≤
      curvNorm S Bm F a σ 0 :=
    ((ofReal_intervalIntegral_le_lintegral haσ.le
      (fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)).trans
      (lintegral_mono fun s => ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (Bm s))).trans
        (twoFormL1LinfNorm_le_curvNorm S Bm F a σ 0)
  have hR' : 1 + ENNReal.ofReal ‖S.bracket.toContinuousBilinearMap‖ *
      ENNReal.ofReal (∫ r in a..σ, ⨆ z : Torus2, ‖F r z 0 1‖) ≤ ENNReal.ofReal k * R := by
    dsimp only [R]
    rw [mul_add, mul_one]
    exact add_le_add hkₑ (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hI)
  calc
    _ ≤ _ := h
    _ ≤ ENNReal.ofReal (C * L) * gronwallFactor (2 * C₀) F a σ * (ENNReal.ofReal k * R) := by
      rw [show C * (σ - a) ^ (1 / 8 : ℝ) * (t - a) ^ (1 / 8 : ℝ) = C * L from mul_assoc _ _ _]
      exact mul_le_mul' (mul_le_mul_right
        (ofReal_exp_curvature01_sq_le_gronwallFactor S Bm haσ.le hC₀) _) hR'
    _ = ENNReal.ofReal (C * L) * ENNReal.ofReal k * gronwallFactor (2 * C₀) F a σ * R := by
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_right
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
        (le_mul_of_one_le_right' (a := R) (one_le_pow₀ (n := 2) hR))

end YangMillsGlobal.Proofs.Section10

end
