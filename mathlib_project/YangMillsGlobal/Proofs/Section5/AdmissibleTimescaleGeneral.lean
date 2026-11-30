/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Analysis.NegHolderSpace
public import YangMillsGlobal.Frozen.CurvNorm.GronwallPertLoss
public import YangMillsGlobal.Frozen.Initial.CovariantHeatJetOrderTwoNormCurv
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Section5.RoughAdmissibleWitness
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
import YangMillsGlobal.YMFlow.RoughBackgroundAdmissibleGeneral

/-!
# Provider for the frozen anchor `admissible_timescale_general_v1`

Registered provider of the SEALED anchor
`YangMillsGlobal.admissible_timescale_general`
(`YangMillsGlobal/Frozen/Section5/AdmissibleTimescaleGeneral.lean`; A-033, R-050).
It applies the internal theorem
`YangMillsGlobal.Proofs.admissible_timescale_general_internal_thm`
(`YMFlow/RoughBackgroundAdmissibleGeneral.lean`) at κ = `kappaOf ϰ`.
As for every provider, no module other than the frozen anchor imports this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs.Section5

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_kappaOf_mem_Ioo :
    ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), 0 < kappaOf ϰ ∧ kappaOf ϰ < 1 / 2 := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ϰ hϰ
  have hϰ₁ : ϰ ≤ 1 := hϰ.2.le.trans (by norm_num)
  exact ⟨pow_pos hϰ.1 _,
    (pow_le_of_le_one hϰ.1.le hϰ₁ (by decide : (64 : ℕ) ≠ 0)).trans_lt hϰ.2⟩

theorem admissible_timescale_general (S : YMHSetting n 𝔤 V) :
  ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
  let κ := kappaOf ϰ
  ∃ c₀ ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℝ), T ∈ Ioc 0 1 →
    ∀ (Bs : ℝ → Torus2 → OneFormVal 𝔤), IsYMFlowOn S (Icc 0 T) Bs →
    ∀ (u₀ : TestDual (OneFormVal 𝔤)), u₀ ∈ negHolderSpace (-κ) →
    ∀ K : ℝ, 1 ≤ K →
    gronwallPertLoss S C₀ T Bs 2 * ENNReal.ofReal (T ^ ((1 - κ) / 2) * K) ≤ ENNReal.ofReal c₀ →
    covariantHeatJetOrderTwoNormCurv S κ (-κ) T Bs u₀ ≤ ENNReal.ofReal K →
    ∃ (B U L : ℝ → Torus2 → OneFormVal 𝔤) (g : ℝ → Torus2 → S.G) (g₀ : Torus2 → S.G),
      RoughAdmissibleWitness S κ C₀ T K C Bs u₀ B U L g g₀ := by
  filter_upwards [YangMillsGlobal.Proofs.admissible_timescale_general_internal_thm S] with C₀ h
  filter_upwards [eventually_kappaOf_mem_Ioo] with ϰ hϰ
  exact h (kappaOf ϰ) hϰ.1 hϰ.2

end YangMillsGlobal.Proofs.Section5

end
